import proofs.Sound.Run.Run

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Five definitions that the laws of the arms of the `%6` case read

`fitsLay` (a noun fits a `$lay`), `hasPartsOrd` (a noun has the parts that a shape names), `loOf` (the need that
`+lerf` asks of the product of a fork), and the statements of two laws as Props: `lawLayOf` for `+lay-of` and
`lawLaxOrd` for `+lax-ord`.  No theorem here.  The laws of the other arms of the `%6` case (`+kerf`,
`+fork-sure`, `+sect`, `+copy`, `+meet`, `+lerf`) are stated in the theorems that prove them, in the files of
the arms. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## `+lay-of` and `+lax-ord` -/

/-- A noun fits a `$lay`: where the lay is a cell the noun is a cell whose halves fit, and nothing fits `%x`.
`%w` and `%p` say nothing about the noun. -/
def fitsLay : Lay → Noun → Bool
  | Lay.w, _ => true
  | Lay.p, _ => true
  | Lay.x, _ => false
  | Lay.cell h t, Noun.cell a b => fitsLay h a && fitsLay t b
  | Lay.cell _ _, Noun.atom _ => false

/-- **L3, `+lay-of`**: the product of a formula fits the lay of the formula, for a subject that fits the lay of
the subject. -/
def lawLayOf (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (nm : Nomm) (sub lay : Lay) (s v : Noun) (fuel : Nat) (t : Trace), layOf nm sub = some lay →
    fitsLay sub s = true → nommF libT gul code fuel t s nm = some (Tone.zero v) → fitsLay lay v = true

/-- A noun has the parts that a shape names: a `%lax` part names none. -/
def hasPartsOrd : NeedOrd → Noun → Bool
  | NeedOrd.none, _ => true
  | NeedOrd.this, _ => true
  | NeedOrd.lax _ _, _ => true
  | NeedOrd.pair p q, Noun.cell a b => hasPartsOrd p a && hasPartsOrd q b
  | NeedOrd.pair _ _, Noun.atom _ => false
  | NeedOrd.both p q, Noun.cell a b => hasPartsOrd p a && hasPartsOrd q b
  | NeedOrd.both _ _, Noun.atom _ => false

/-- **L4, `+lax-ord`**: a noun that fits the lay of either branch has every part that the need names. -/
def lawLaxOrd : Prop :=
  ∀ (s : NeedOrd) (a b : Lay) (v : Noun), fitsLay a v = true ∨ fitsLay b v = true →
    hasPartsOrd (laxOrd s a b) v = true

/-- The need that `+lerf` asks of the product of the fork: `(lax-ord (lazy-want laz) (lay-of q %p) (lay-of r %p))`
on the entries of the need.  `lay` is `+lay-of`: `layOf` at `mono` `&`, `layOfR` with the shapes of the callees at
`mono` `|`. -/
def loOf (laz : Lazy LS) (q r : Nomm) (lay : Nomm → Lay → Option Lay := layOf) : Option NeedOrd :=
  (lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS)).bind fun w => (lay q Lay.p).bind fun a => (lay r Lay.p).map fun b =>
    laxOrd w a b

end Formalization.SkaModel.RunSpec
