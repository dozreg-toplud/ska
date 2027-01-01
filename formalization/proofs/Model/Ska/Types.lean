import core.Nock
import proofs.Model.Fuel
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Interpreter/Types.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

namespace Tag
def void : Nat := 0x64696f76
def hunk : Nat := 0x6b6e7568
def hand : Nat := 0x646e6168
def lose : Nat := 0x65736f6c
def mean : Nat := 0x6e61656d
def spot : Nat := 0x746f7073
def meaf : Nat := 0x6661656d
def meac : Nat := 0x6361656d
def bare : Nat := 0x65726162
def memo : Nat := 0x6f6d656d
end Tag

/-- `hint-trace`: the dynamic hints that only keep a frame on the trace, which `+mink` pushes and which `%htp`
pushes: `?(%hunk %hand %lose %mean %spot)`.  The other dynamic hints are `hint-token`, the tags of `%hdp` and
`%hde`. -/
inductive TraceTag where
  | hunk | hand | lose | mean | spot
  deriving DecidableEq, Repr

/-- The tag as an atom. -/
def TraceTag.toNat : TraceTag → Nat
  | TraceTag.hunk => Tag.hunk
  | TraceTag.hand => Tag.hand
  | TraceTag.lose => Tag.lose
  | TraceTag.mean => Tag.mean
  | TraceTag.spot => Tag.spot

/-- `?=(hint-trace n)`: the tag of a dynamic hint as a `hint-trace`, where it is one. -/
def traceTag? (n : Nat) : Option TraceTag :=
  if n = Tag.hunk then some TraceTag.hunk
  else if n = Tag.hand then some TraceTag.hand
  else if n = Tag.lose then some TraceTag.lose
  else if n = Tag.mean then some TraceTag.mean
  else if n = Tag.spot then some TraceTag.spot
  else none

theorem traceTag?_toNat (t : TraceTag) : traceTag? t.toNat = some t := by cases t <;> decide

theorem toNat_of_traceTag? {n : Nat} {t : TraceTag} (h : traceTag? n = some t) : t.toNat = n := by
  unfold traceTag? at h
  repeat (first | split at h | (cases h; subst_vars; rfl) | cases h)

theorem TraceTag.toNat_ne_meaf (t : TraceTag) : t.toNat ≠ Tag.meaf := by cases t <;> decide

theorem TraceTag.toNat_ne_meac (t : TraceTag) : t.toNat ≠ Tag.meac := by cases t <;> decide

/-- A Hoon list. -/
def listNoun {α : Type} (f : α → Noun) : List α → Noun
  | [] => A 0
  | x :: xs => C (f x) (listNoun f xs)

/-- A Hoon unit. -/
def unitNoun {α : Type} (f : α → Noun) : Option α → Noun
  | Option.none => A 0
  | Option.some x => C (A 0) (f x)

/-- The operations of `+by` on a `(map @ v)` that the interpreter uses, and
the laws they satisfy on maps that pass `+apt:by`.  An instance is a model of
Hoon's treaps: `toNoun` is the treap, and `get`, `put`, `del` are `+get:by`,
`+put:by` and `+del:by`. -/
class HoonMap (Map : Type → Type) where
  empty : Map ν
  get : Map ν → Nat → Option ν
  put : Map ν → Nat → ν → Map ν
  del : Map ν → Nat → Map ν
  toNoun : (ν → Noun) → Map ν → Noun
  get_empty (k : Nat) : get (empty : Map ν) k = Option.none
  get_put (m : Map ν) (k : Nat) (v : ν) (k' : Nat) :
    get (put m k v) k' = if k' = k then some v else get m k'
  get_del (m : Map ν) (k k' : Nat) :
    get (del m k) k' = if k' = k then Option.none else get m k'
  toNoun_empty (f : ν → Noun) : toNoun f (empty : Map ν) = A 0

/-- `cape`: `yes` is `&` (known), `no` is `|` (not known). -/
inductive Cape where
  | yes : Cape
  | no : Cape
  | cell : Cape → Cape → Cape
  deriving DecidableEq, Repr

def Cape.toNoun : Cape → Noun
  | yes => A 0
  | no => A 1
  | cell h t => C h.toNoun t.toNoun

/-- `sock`: `void` is the empty set of nouns. -/
inductive Sock where
  | void : Sock
  | mk : Cape → Noun → Sock
  deriving DecidableEq, Repr

def Sock.toNoun : Sock → Noun
  | void => A Tag.void
  | mk c d => C c.toNoun d

/-- `bell`: a function, as the subject it is compiled for and its formula.
The type says `fol=^`: a formula that is a cell. -/
structure Bell where
  less : Sock
  fol : Noun
  deriving DecidableEq, Repr

def Bell.toNoun (b : Bell) : Noun := C b.less.toNoun b.fol

/-- `ring`: `[=path axe=@]`, a path of knots and an axis. -/
structure Ring where
  path : List Nat
  axe : Nat
  deriving DecidableEq, Repr

/-- `$need-ordered` (Hoon line 3126).  `lax h t`: the noun comes either whole or in its parts (`$need`). -/
inductive NeedOrd where
  | pair : NeedOrd → NeedOrd → NeedOrd
  | both : NeedOrd → NeedOrd → NeedOrd
  | this : NeedOrd
  | none : NeedOrd
  | lax : NeedOrd → NeedOrd → NeedOrd
  deriving DecidableEq, Repr

/-- `$rets` (products in parts): the shape a function returns its product in.  `one` is `~`, a noun in one
register; `pair p q` is `[%c p q]`, a pair whose halves are returned apart.  The Hoon has no sums (`%m`, `%k`
of `shape` are not ported). -/
inductive Rets where
  | one : Rets
  | pair (p q : Rets) : Rets
  deriving DecidableEq, Repr

/-! The tags of `$rets` and `$form`: `%c` (of both), `%top`, `%one`, `%a`, `%k`, `%n`.  The names are long
because many files open `Tag`. -/
namespace Tag
def formC : Nat := 0x63
def formTop : Nat := 0x706f74
def formOne : Nat := 0x656e6f
def formA : Nat := 0x61
def formK : Nat := 0x6b
def formN : Nat := 0x6e
end Tag

def Rets.toNoun : Rets → Noun
  | one => A 0
  | pair p q => C (A Tag.formC) (C p.toNoun q.toNoun)

/-- `+rets-size`: the registers of a shape. -/
def Rets.size : Rets → Nat
  | one => 1
  | pair p q => p.size + q.size

/-- The walk of `+eval-box`: the noun of the shape made of the first values of the list, and the values left.
`none` is the crash on a list that is too short (`?>  ?=(^ v)`). -/
def Rets.boxGo : Rets → List Noun → Option (Noun × List Noun)
  | one, [] => Option.none
  | one, x :: xs => some (x, xs)
  | pair p q, v => (boxGo p v).bind fun (h, v1) => (boxGo q v1).bind fun (t, v2) => some (C h t, v2)

/-- `+eval-box`: the parts of a product, in the order of the registers, consed by the shape.  Values past the
shape are dropped, as the Hoon drops them (`=<  -`). -/
def Rets.box (sap : Rets) (v : List Noun) : Option Noun := (sap.boxGo v).map (·.1)

/-- `+eval-parts`: the parts of a product of the shape `sap`, in the order of the registers.  `none` is the crash on
an atom where the shape has a pair (`?>  ?=(^ w)`). -/
def Rets.parts : Rets → Noun → Option (List Noun)
  | one, w => some [w]
  | pair p q, Noun.cell h t => (parts p h).bind fun a => (parts q t).map fun b => a ++ b
  | pair _ _, Noun.atom _ => Option.none

/-- `$form` (products in parts): what `+rets-scc` knows of the structure of a product.  `top`: nothing yet (a
crash, a callee not analysed yet); `one`: a noun; `a`: an atom; `k n`: the constant `n`; `c h t`: a pair made by
the function or returned in parts by a callee; `n h t`: a pair that exists already (a noun the function fetched
into).  The name is not `Form`: that is the form of a `%lax` request in the statement about `+run`
(`RunSpec.Form`). -/
inductive ProdForm where
  | top : ProdForm
  | one : ProdForm
  | a : ProdForm
  | k (n : Noun) : ProdForm
  | c (h t : ProdForm) : ProdForm
  | n (h t : ProdForm) : ProdForm
  deriving DecidableEq, Repr

def ProdForm.toNoun : ProdForm → Noun
  | top => A Tag.formTop
  | one => A Tag.formOne
  | a => A Tag.formA
  | k x => C (A Tag.formK) x
  | c h t => C (A Tag.formC) (C h.toNoun t.toNoun)
  | n h t => C (A Tag.formN) (C h.toNoun t.toNoun)

structure Jmp where
  args : List (Option Nat)
  there : Nat
  deriving DecidableEq, Repr

inductive Pole where
  | imm (n : Noun) (d : Nat)
  | mov (s d : Nat)
  | inc (s d : Nat)
  | con (h t d : Nat)
  | hed (s d : Nat)
  | tal (s d : Nat)
  | cel (p : Nat)
  | lob (p : Nat)
  | equ (l r : Nat)
  | hsp (n : Nat) (f : Noun)
  | hse (n : Nat) (f : Noun)
  | hdp (n : Nat) (p : Nat) (f : Noun)
  | hde (n : Nat) (p : Nat) (f : Noun)
  /-- `[%htp n p f]`: push the frame `[n p]` on the trace (`n=hint-trace`); no token is kept. -/
  | htp (n : TraceTag) (p : Nat) (f : Noun)
  | hmp (a : Bell) (v : List Nat) (f : Noun)
  | hcp (n : Noun) (f : Noun)
  /-- `[%hte ~]`: pop the trace, whatever pushed the frame (`%htp`, `%hmp`, `%hcp`). -/
  | hte
  | spy (e p d : Nat)
  | nok (u f d : Nat)
  | cal (a : Bell) (v : List Nat) (d : Nat)
  | caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring)
  | cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun)
  | csl (a : Bell) (s d : Nat)
  | csf (a : Bell) (s d : Nat) (n : Ring)
  | csm (a : Bell) (s d : Nat) (k : Noun)
  /-- `[%rtl i d]` (products in parts): part `i` of the product of the call right before it, into `d`.  It
  stands only behind a `%cal` or `%caf` whose callee returns in parts, or behind another `%rtl` of that call
  (`RtlBehind` of `proofs/Model/Ska/RtlBehind.lean`). -/
  | rtl (i d : Nat)
  deriving DecidableEq, Repr

/-- `termin-out`: `termin` and `%lti`. -/
inductive Termin where
  | clq (s : Nat) (z o : Jmp)
  | eqq (l r : Nat) (z o : Jmp)
  | brn (s : Nat) (z o : Jmp)
  | brz (s : Nat) (z o : Jmp)
  | hop (t : Jmp)
  | jmp (a : Bell) (v : List Nat)
  | jmf (a : Bell) (v : List Nat) (n : Ring)
  | jsp (a : Bell) (s : Nat)
  | jsf (a : Bell) (s : Nat) (n : Ring)
  | don (s : Nat)
  /-- `[%dox v n]` (products in parts): return a product of the shape `n`, its parts in the registers `v`
  (`v=(lest @uvre)`: the list is not empty, and has `n.size` registers). -/
  | dox (v : List Nat) (n : Rets)
  | bom (o : Option Nat)
  | lti (n : Nat) (s : Nat) (z o : Jmp)
  deriving DecidableEq, Repr

/-- `blob-out`: a basic block. -/
structure Blob where
  par : List Nat
  body : List Pole
  fin : Termin
  deriving DecidableEq, Repr

/-- A frame of a trace: its tag and its datum. -/
abbrev Frame := Nat × Noun

abbrev Trace := List Frame

inductive Tone where
  | zero (product : Noun)
  | one (block : Noun)
  | two (trace : Trace)
  deriving DecidableEq, Repr

/-- `?=(hint-trace n)` as a test: the frames that `+mink` pushes for a dynamic hint. -/
def stopTag (n : Nat) : Bool :=
  n = Tag.hunk || n = Tag.hand || n = Tag.lose || n = Tag.mean || n = Tag.spot

theorem stopTag_eq (n : Nat) : stopTag n = (traceTag? n).isSome := by
  unfold stopTag traceTag?
  by_cases h1 : n = Tag.hunk
  · subst h1; decide
  by_cases h2 : n = Tag.hand
  · subst h2; decide
  by_cases h3 : n = Tag.lose
  · subst h3; decide
  by_cases h4 : n = Tag.mean
  · subst h4; decide
  by_cases h5 : n = Tag.spot
  · subst h5; decide
  simp [h1, h2, h3, h4, h5]

theorem TraceTag.stopTag (t : TraceTag) : stopTag t.toNat = true := by cases t <;> decide

/-- The product of a scry gate, `(unit (unit))`, as `+mink` and `%spy` take
it apart: `~` is a block, `[~ ~]` a failure, `[~ ~ v]` a value.  The heads
of the cells are not looked at; any other noun is a crash (`none`). -/
inductive ScryRes where
  | block : ScryRes
  | hunk : ScryRes
  | val (v : Noun) : ScryRes

def scryDecode : Noun → Option ScryRes
  | Noun.atom 0 => some ScryRes.block
  | Noun.cell _ (Noun.atom 0) => some ScryRes.hunk
  | Noun.cell _ (Noun.cell _ v) => some (ScryRes.val v)
  | _ => Option.none

end SkaModel
end Formalization
