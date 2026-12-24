import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CompModel.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The operations of `+in` on a `(set @)` that `+comp` uses. -/
class HoonSet (S : Type) where
  empty : S
  /-- The elements, in the order `~(rep in s)` visits them. -/
  toList : S → List Nat
  put : S → Nat → S
  uni : S → S → S
  /-- `=(~ s)`. -/
  isEmpty : S → Bool
  /-- `?=(?(~ [%1 ~ ~]) s)`. -/
  small : S → Bool
  toNoun : S → Noun
  mem_empty (x : Nat) : x ∉ toList empty
  mem_put (s : S) (x y : Nat) : y ∈ toList (put s x) ↔ y = x ∨ y ∈ toList s
  mem_uni (a b : S) (y : Nat) : y ∈ toList (uni a b) ↔ y ∈ toList a ∨ y ∈ toList b
  isEmpty_iff (s : S) : isEmpty s = true ↔ toList s = []
  small_iff (s : S) : small s = true ↔ ∀ x ∈ toList s, x = 1
  toNoun_empty : toNoun empty = A 0

variable {S : Type} [HoonSet S]

/-- One axis put into a list that falls: in front of the first smaller axis; an axis that is in the list
already is not put again. -/
def looksIns (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: r => if y < x then x :: y :: r else if y = x then y :: r else y :: looksIns x r

/-- The members of a list, each once, from the largest down. -/
def looksL (l : List Nat) : List Nat := l.foldr looksIns []

/-- **`+looks`** (Hoon line 7846): `(sort ~(tap in lok) gth)`, the looks of a block in the order EVERY fold over
a look set takes them (`%+  roll  (looks lok)`): from the largest axis down, so a look below another look is
taken first.  It is a function of the MEMBERS of the set (`looks_ext`, `lemmas/RunS/Looks.lean`): the order of
the treap (`HoonSet.toList`, the order of `~(rep in lok)`) is not read by any fold over a look set. -/
def looks (lok : S) : List Nat := looksL (HoonSet.toList lok)

/-- `~(run in s)`: the set of the images.  A treap is fixed by its
elements, so the order of the insertions does not matter. -/
def setRun (f : Nat → Nat) (s : S) : S :=
  (HoonSet.toList s).foldr (fun x acc => HoonSet.put acc (f x)) HoonSet.empty

/-- The singleton `[x ~ ~]`. -/
def setOne (x : Nat) : S := HoonSet.put HoonSet.empty x

/-- `$need` (Hoon line 2841).  `lax g r h t`: the noun comes either whole, in `r`, or in its parts, in the
registers of `h` and `t`, and the flag `g` tells which (0 whole, 1 parts). -/
inductive Need where
  | pair (p q : Need)
  | both (r : Nat) (h t : Need)
  | this (r : Nat)
  | none
  | lax (g r : Nat) (h t : Need)
  deriving DecidableEq, Repr

structure Sure (S : Type) where
  ned : Need
  lok : S

/-- `*sure`, `[[%none ~] ~]`. -/
def Sure.bunt : Sure S := ⟨Need.none, HoonSet.empty⟩

/-- `+cons-need`. -/
def consNeed (a b : Need) : Need :=
  if a = Need.none ∧ b = Need.none then Need.none else Need.pair a b

/-- `+flatten-need`. -/
def flattenNeed : Need → List Nat
  | Need.none => []
  | Need.this r => [r]
  | Need.pair p q => flattenNeed p ++ flattenNeed q
  | Need.both r h t => r :: (flattenNeed h ++ flattenNeed t)
  | Need.lax g r h t => g :: r :: (flattenNeed h ++ flattenNeed t)

/-- `+lax-whole` (Hoon line 6132) on the fields of a `%lax` need: the ops that meet it with the noun in `src`.
The registers of its parts get 0, which nothing reads. -/
def laxWholeOps (src g r : Nat) (h t : Need) : List Pole :=
  Pole.mov src r :: Pole.imm (A 0) g :: (flattenNeed h ++ flattenNeed t).map fun x => Pole.imm (A 0) x

/-- `+lax-parts` (Hoon line 6141) on the fields of a `%lax` need: the ops for one that is met by its parts. -/
def laxPartsOps (g r : Nat) : List Pole := [Pole.imm (A 1) g, Pole.imm (A 0) r]

/-- `(lazy-from-reg r)`, `(lazy-from-need this+r)`. -/
def lazyReg (r : Nat) : Sure S := ⟨Need.this r, HoonSet.empty⟩

structure Gen (Map : Type → Type) where
  re : Nat
  bo : Nat
  id : Nat
  /-- `?=(%drop mode.gen)`. -/
  drop : Bool
  blocks : Map Blob
  /-- `tags`: the region of each lazy block, a list of `@uxid`. -/
  tags : Map (List Nat)
  /-- `cond`: a proxy register to its definition and region. -/
  cond : Map (Nat × List Nat)

variable {Map : Type → Type} [HoonMap Map]

/-- The arms of `+comp` thread `gen`; `none` is a crash. -/
abbrev CM (Map : Type → Type) := StateT (Gen Map) Option

/-- `+re`: a fresh register. -/
def re : CM Map Nat := fun g => some (g.re, { g with re := g.re + 1 })

/-- `+oo`: a fresh block label. -/
def oo : CM Map Nat := fun g => some (g.bo, { g with bo := g.bo + 1 })

/-- `+set-tag`: the region of block `o`, unless dropping. -/
def setTag (o : Nat) (region : List Nat) : CM Map Unit := fun g =>
  some ((), if g.drop then g else { g with tags := HoonMap.put g.tags o region })

/-- `+emir`: put a block, unless dropping. -/
def emir (o : Nat) (b : Blob) : CM Map Unit := fun g =>
  some ((), if g.drop then g else { g with blocks := HoonMap.put g.blocks o b })

/-- `+emit`: a block under a fresh label. -/
def emit (b : Blob) : CM Map Nat := do
  let o ← oo
  emir o b
  pure o

/-- `+add-ops`: put ops in front of the body of block `o`. -/
def addOps (o : Nat) (ops : List Pole) : CM Map Unit := fun g =>
  if g.drop then some ((), g) else
  (HoonMap.get g.blocks o).map fun b =>
    ((), { g with blocks := HoonMap.put g.blocks o { b with body := ops ++ b.body } })

/-- A jump without arguments. -/
def jmp0 (o : Nat) : Jmp := ⟨[], o⟩

/-- The loop of `+from-sure`: the need `ned` of the noun at `axe`, as a
need of the noun that holds it. -/
def fromPath (ned : Need) (axe : Nat) : Need :=
  if _h : axe ≤ 1 then ned
  else if cap axe = 2 then Need.pair (fromPath ned (mas axe)) Need.none
  else Need.pair Need.none (fromPath ned (mas axe))
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+from-sure` (Hoon line 6360).  `(peg axe x)` asserts `x ≠ 0` (`?<  =(0 b)` of `+peg`), so a look 0 in `lok.sur`
is a crash in the two branches that run `peg` over the looks (6369, 6370).  The branch `=(~ lok.sur)` (6368) does
not run it, and an empty set has no look (`HoonSet.isEmpty_iff`), so the one test in front of the branches is `none`
exactly where the Hoon does not return (track GRD, 2026-12-23). -/
def fromSure (axe : Nat) (sur : Sure S) : Option (Sure S) :=
  if axe = 0 then Option.none else
  if 0 ∈ HoonSet.toList sur.lok then Option.none else
  if sur.ned = Need.none then
    if axe = 1 then Option.none else
    some ⟨Need.none, if HoonSet.isEmpty sur.lok then setOne axe else setRun (Hoon.pegF axe) sur.lok⟩
  else some ⟨fromPath sur.ned axe, setRun (Hoon.pegF axe) sur.lok⟩

/-- `+must` (Hoon line 6477).  A `%lax` need is a crash (`%must-lax`). -/
def must (ned : Need) : CM Map (Nat × Need) :=
  match ned with
  | Need.both r _ _ => pure (r, ned)
  | Need.this r => pure (r, ned)
  | Need.pair p q => do let r ← re; pure (r, Need.both r p q)
  | Need.none => do let r ← re; pure (r, Need.this r)
  | Need.lax _ _ _ _ => fun _ => Option.none

/-- `+must-at` (Hoon line 6491): `+must` in block `o`, which gets the ops for a `%lax` need: it is met with the
noun whole. -/
def mustAt (o : Nat) (ned : Need) : CM Map (Nat × Need) :=
  match ned with
  | Need.lax g r h t => do
      let w ← re
      addOps o (laxWholeOps w g r h t)
      pure (w, Need.this w)
  | _ => must ned

/-- `+split-need`. -/
def splitNeed (ned : Need) (o : Nat) : CM Map (Need × Need) :=
  match ned with
  | Need.pair p q => pure (p, q)
  | Need.none => pure (Need.none, Need.none)
  | Need.this r => do
      let h ← re
      let t ← re
      addOps o [Pole.con h t r]
      pure (Need.this h, Need.this t)
  | Need.both r h t => do
      let hed ← mustAt o h
      let tel ← mustAt o t
      addOps o [Pole.con hed.1 tel.1 r]
      pure (hed.2, tel.2)
  | Need.lax g r h t => do
      addOps o (laxPartsOps g r)
      pure (h, t)

/-- The fold of `+split-sure` over the looked-at axes (`%+  roll  (looks lok.sur)`, Hoon line 6546). -/
def splitLok (lok : S) : Option (S × S) :=
  (looks lok).foldl (fun acc axe => acc.bind fun (h, t) =>
    if axe = 0 then Option.none
    else if axe = 1 ∨ axe = 2 ∨ axe = 3 then some (h, t)
    else if cap axe = 2 then some (HoonSet.put h (mas axe), t)
    else some (h, HoonSet.put t (mas axe))) (some (HoonSet.empty, HoonSet.empty))

/-- `+split-sure`. -/
def splitSure (sur : Sure S) (o : Nat) : CM Map (Sure S × Sure S) := fun g =>
  (splitLok sur.lok).bind fun (lh, lt) =>
    (splitNeed sur.ned o g).map fun ((nh, nt), g') => ((⟨nh, lh⟩, ⟨nt, lt⟩), g')

/-- `+gep` (an arm of the library at the end of the file): the axis of `b`
within the axis `a`, when `b` is `a` or below it.  `none` is a crash (the
`?<` on a zero axis), `some none` is `~`. -/
def gep (a b : Nat) : Option (Option Nat) :=
  if a = 0 then Option.none else
  if b = 0 then Option.none else
  if a = b then some (some 1) else
  if b < a then some Option.none else
  let difWid := Hoon.metF 0 b - Hoon.metF 0 a
  let topB := b / 2 ^ difWid
  if topB ≠ a then some Option.none else
  let x := 2 ^ difWid
  let lowB := b &&& (x - 1)
  some (some (lowB ||| x))

/-- One step of the `roll` of `+into-sure` over the looks (`(looks lok.sur)`, Hoon line 6461): an axis
under `axe` goes to the donor's looks as an axis within it (or nowhere, when
it is `axe` itself), any other to the recipient's. -/
def intoStep (axe : Nat) (acc : Option (S × S)) (l : Nat) : Option (S × S) :=
  acc.bind fun (ld, lr) =>
    if axe = 0 then Option.none else
    match gep axe l with
    | Option.none => Option.none
    | some Option.none => some (ld, HoonSet.put lr l)
    | some (some r) => if r = 1 then some (ld, lr) else some (HoonSet.put ld r, lr)

/-- The looks of the donor and of the recipient, before `+into-sure` adds
`axe` to the latter (`%+  roll  (looks lok.sur)`, Hoon line 6461). -/
def intoLok (axe : Nat) (lok : S) : Option (S × S) :=
  (looks lok).foldl (intoStep axe) (some (HoonSet.empty, HoonSet.empty))

/-- The gate of the `roll` at the end of `+into-need`: the need built so far
goes into the head when the path went into the head. -/
def side (h : Bool) (acc n : Need) : Need := if h then consNeed acc n else consNeed n acc

/-- `(roll tack ...)` from `[%none ~]`. -/
def rollTack (tack : List (Bool × Need)) : Need :=
  tack.foldl (fun acc e => side e.1 acc e.2) Need.none

/-- The loop of `+into-need`.  Its axis is never `0` (`+into-need` checks
it, and `mas` of an axis of at least `2` is at least `1`), so its test
`=(1 axe)` is `axe ≤ 1` here. -/
def intoLoop (o : Nat) (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole) :
    CM Map (Need × Need) :=
  if _h : axe ≤ 1 then do
    addOps o ops
    pure (ned, rollTack tack)
  else
    let h := decide (cap axe = 2)
    match ned with
    | Need.none => intoLoop o (mas axe) Need.none ((h, Need.none) :: tack) ops
    | Need.this r => do
        let l ← re
        let r' ← re
        intoLoop o (mas axe) (Need.this (if h then l else r')) ((h, Need.this (if h then r' else l)) :: tack)
          (Pole.con l r' r :: ops)
    | Need.pair p q =>
        intoLoop o (mas axe) (if h then p else q) ((h, if h then q else p) :: tack) ops
    | Need.both r hh t => do
        let l ← mustAt o hh
        let r' ← mustAt o t
        intoLoop o (mas axe) (if h then l.2 else r'.2) ((h, if h then r'.2 else l.2) :: tack)
          (Pole.con l.1 r'.1 r :: ops)
    -- an edit makes the noun of parts: `$(ned [h.ned t.ned], ops (weld (lax-parts ned) ops))`, the axis as it
    -- was, which is the case of a pair above
    | Need.lax g r hh t =>
        intoLoop o (mas axe) (if h then hh else t) ((h, if h then t else hh) :: tack) (laxPartsOps g r ++ ops)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+into-need`. -/
def intoNeed (axe : Nat) (ned : Need) (o : Nat) : CM Map (Need × Need) :=
  if axe = 0 then fun _ => Option.none else
  if axe = 1 then pure (ned, Need.none) else
  intoLoop o axe ned [] []

/-- `+into-sure`. -/
def intoSure (axe : Nat) (sur : Sure S) (o : Nat) : CM Map (Sure S × Sure S) := fun g =>
  (intoLok axe sur.lok).bind fun (ld, lr) =>
    (intoNeed axe sur.ned o g).map fun ((nd, nr), g') =>
      ((⟨nd, ld⟩, ⟨nr, if axe = 1 then lr else HoonSet.put lr axe⟩), g')

/-- The number of the nodes of a need: a measure for the recursions that do not go by the structure. -/
def Need.size : Need → Nat
  | Need.none => 1
  | Need.this _ => 1
  | Need.pair p q => p.size + q.size + 1
  | Need.both _ h t => h.size + t.size + 1
  | Need.lax _ _ h t => h.size + t.size + 1

/-- `?=(%lax -.ned)`. -/
def Need.isLax : Need → Bool
  | Need.lax _ _ _ _ => true
  | _ => false

/-- The need `r` as a `%both`, for `+copy-need-make-ops`: `?@(-.r [r gen] =^(x gen re [[%both x r] gen]))`, where
`r` is a pair or a `%both`.  Any other need is not passed. -/
def bothOf : Need → CM Map (Option (Nat × Need × Need))
  | Need.both x h t => pure (some (x, h, t))
  | Need.pair p q => do let x ← re; pure (some (x, p, q))
  | _ => pure Option.none

/-- `+copy-need-make-ops` (Hoon line 6548): one need for two of the same noun, and the moves.  The loop, with its
accumulator `ops`.  The swap `$(l r, r l)` for a `%lax` need on the right alone is a call of the loop, so the
recursion is by the sizes and then by that case. -/
def copyNeed (l r : Need) (ops : List Pole) : CM Map (Need × List Pole) :=
  match l, r with
  | Need.none, r => pure (r, ops)
  | l, Need.none => pure (l, ops)
  -- `%lax` gives way to a need that is sure
  | Need.lax gl rl hl tl, Need.lax gr rr hr tr => do
      let (a, ops) ← copyNeed hl hr (Pole.mov gl gr :: Pole.mov rl rr :: ops)
      let (b, ops) ← copyNeed tl tr ops
      pure (Need.lax gl rl a b, ops)
  | Need.this x, Need.lax gr rr hr tr => copyNeed (Need.lax gr rr hr tr) (Need.this x) ops
  | Need.both x h t, Need.lax gr rr hr tr => copyNeed (Need.lax gr rr hr tr) (Need.both x h t) ops
  | Need.pair p q, Need.lax gr rr hr tr => copyNeed (Need.lax gr rr hr tr) (Need.pair p q) ops
  | Need.lax gl rl hl tl, Need.this x => pure (Need.this x, laxWholeOps x gl rl hl tl ++ ops)
  | Need.lax gl rl hl tl, Need.both x h t => pure (Need.both x h t, laxWholeOps x gl rl hl tl ++ ops)
  | Need.lax gl rl hl tl, Need.pair p q => do
      let (a, ops) ← copyNeed hl p (laxPartsOps gl rl ++ ops)
      let (b, ops) ← copyNeed tl q ops
      pure (Need.pair a b, ops)
  | Need.this rl, Need.this rr => pure (Need.this rl, Pole.mov rl rr :: ops)
  | Need.this rl, Need.both x h t => pure (Need.both x h t, Pole.mov x rl :: ops)
  | Need.this rl, Need.pair p q => do
      let x ← re
      pure (Need.both x p q, Pole.mov x rl :: ops)
  | Need.both x h t, Need.this rr => pure (Need.both x h t, Pole.mov x rr :: ops)
  | Need.pair p q, Need.this rr => do
      let x ← re
      pure (Need.both x p q, Pole.mov x rr :: ops)
  | Need.both rl hl tl, Need.both x hr tr => do
      let (a, ops) ← copyNeed hl hr (Pole.mov x rl :: ops)
      let (b, ops) ← copyNeed tl tr ops
      pure (Need.both x a b, ops)
  | Need.both rl hl tl, Need.pair p q => do
      let x ← re
      let (a, ops) ← copyNeed hl p (Pole.mov x rl :: ops)
      let (b, ops) ← copyNeed tl q ops
      pure (Need.both x a b, ops)
  | Need.pair pl ql, Need.pair pr qr => do
      let (a, ops) ← copyNeed pl pr ops
      let (b, ops) ← copyNeed ql qr ops
      pure (consNeed a b, ops)
  | Need.pair pl ql, Need.both x h t => do
      let (a, ops) ← copyNeed pl h ops
      let (b, ops) ← copyNeed ql t ops
      pure (Need.both x a b, ops)
termination_by (l.size + r.size, if r.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals simp [Need.size, Need.isLax]
  all_goals omega

/-- The register, head and tail of a need, as the loop of `+sure-require-look` takes it apart (`here`, `h`,
`t`).  The loop does not come here with a `%lax` need: it makes it a `%this` first. -/
def split3 : Need → Option Nat × Need × Need
  | Need.none => (Option.none, Need.none, Need.none)
  | Need.this r => (some r, Need.none, Need.none)
  | Need.pair p q => (Option.none, p, q)
  | Need.both r h t => (some r, h, t)
  | Need.lax _ r _ _ => (some r, Need.none, Need.none)

/-- The end of that loop: `?~  here  [x lop]`, `?@  -.x  [%this u.here]`, `[%both u.here x]`. -/
def wrapN : Option Nat → Need → Need
  | Option.none, x => x
  | some r, Need.pair p q => Need.both r p q
  | some r, _ => Need.this r

/-- The loop of `+sure-require-look` (Hoon line 7379) for one axis, with the ops `lop` for the `%lax` needs that
the look goes into: such a noun is taken whole, into a new register, and its `%lax` need is met from that. -/
def lookPath (ned : Need) (axe : Nat) (lop : List Pole) : CM Map (Need × List Pole) :=
  if _h : axe ≤ 1 then
    match ned with
    | Need.none => do let r ← re; pure (Need.this r, lop)
    | Need.this r => pure (Need.this r, lop)
    | Need.pair p q => pure (Need.pair p q, lop)
    | Need.both r h t => pure (Need.both r h t, lop)
    | Need.lax g r h t => pure (Need.lax g r h t, lop)
  else
    match ned with
    | Need.lax g r h t => do
        let w ← re
        lookPath (Need.this w) axe (laxWholeOps w g r h t ++ lop)
    | ned =>
      if cap axe = 2 then do
        let (x, lop) ← lookPath (split3 ned).2.1 (mas axe) lop
        pure (wrapN (split3 ned).1 (consNeed x (split3 ned).2.2), lop)
      else do
        let (x, lop) ← lookPath (split3 ned).2.2 (mas axe) lop
        pure (wrapN (split3 ned).1 (consNeed (split3 ned).2.1 x), lop)
termination_by (axe, if ned.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by simp [Need.isLax])
  all_goals exact Prod.Lex.left _ _ (mas_lt axe (by omega))

/-- `+sure-require-look` (Hoon line 7511): the need with a register for each looked-at axis the need does not
reach, and the ops for the `%lax` needs that a look goes into.  The fold is `%+  roll  (looks lok.sur)` (line
7519): a look under another look is taken first, so the upper look finds a cell and leaves it. -/
def sureRequireLook (sur : Sure S) : CM Map (Need × List Pole) :=
  (looks sur.lok).foldl (fun acc axe => do
    let (ned, lop) ← acc
    if axe = 1 then pure (ned, lop) else
    if axe = 0 then fun _ => Option.none else
    lookPath ned axe lop) (pure (sur.ned, []))

/-- `+crash-need` (Hoon line 6086) at a block that is no soft label, with an immediate atom (`%&`) or a
register (`%|`).  The fill puts a zero into each register of the need, except the register that holds the atom,
which is defined already (`?:  &(?=(%| -.atom) =(x p.atom))  ~`). -/
def crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : CM Map Unit :=
  match atom with
  | Sum.inr p => addOps o (Pole.cel p :: ((flattenNeed ned).filter (· != p)).map fun x => Pole.imm (A 0) x)
  | Sum.inl n => do
      let r ← re
      addOps o (Pole.imm (A n) r :: Pole.cel r :: (flattenNeed ned).map fun x => Pole.imm (A 0) x)

/-- The loop of `+mede` (Hoon line 5991) at a block that is no soft label: the constant `som` into the
registers of `ned`. -/
def medeLoop (o : Nat) : Noun → Need → CM Map Unit
  | _, Need.none => pure ()
  | som, Need.this r => addOps o [Pole.imm som r]
  | som, Need.lax g r h t => addOps o (Pole.imm som r :: (laxWholeOps r g r h t).tail)
  | Noun.atom n, Need.pair p q => crashNeed o (Sum.inl n) (Need.pair p q)
  | Noun.cell a b, Need.pair p q => do medeLoop o a p; medeLoop o b q
  | Noun.atom n, Need.both r h t => crashNeed o (Sum.inl n) (Need.both r h t)
  | Noun.cell a b, Need.both r h t => do
      addOps o [Pole.imm (C a b) r]
      medeLoop o a h
      medeLoop o b t

/-- `+forl`: a loobean into register `r`, from the two blocks returned. -/
def forl (r o : Nat) : CM Map (Nat × Nat) := do
  let r0 ← re
  let r1 ← re
  let barg ← emit ⟨[r], [], Termin.hop (jmp0 o)⟩
  let if0 ← emit ⟨[], [Pole.imm (A 0) r0], Termin.hop ⟨[some r0], barg⟩⟩
  let if1 ← emit ⟨[], [Pole.imm (A 1) r1], Termin.hop ⟨[some r1], barg⟩⟩
  pure (if0, if1)

namespace HintTag
def bout : Nat := 0x74756f62
def xray : Nat := 0x79617278
def spin : Nat := 0x6e697073
def jinx : Nat := 0x786e696a
def live : Nat := 0x6576696c
def slog : Nat := 0x676f6c73
end HintTag

/-- `$hint-static`, `?(%bout %xray)`. -/
def hintStatic (t : Nat) : Bool := t = HintTag.bout || t = HintTag.xray

/-- `$hint-dynamic`: `?(%bout %xray %spin %jinx %live hint-dynamic-stop)`,
with `$hint-dynamic-stop` `?(%hunk %hand %lose %mean %spot %slog)`. -/
def hintDynamic (t : Nat) : Bool :=
  t = HintTag.bout || t = HintTag.xray || t = HintTag.spin || t = HintTag.jinx || t = HintTag.live ||
  t = Tag.hunk || t = Tag.hand || t = Tag.lose || t = Tag.mean || t = Tag.spot || t = HintTag.slog

/-- `|(a b)`: `b` is not evaluated when `a` is yes, so a crash in it is
not reached. -/
def orB : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | some false, b => b
  | Option.none, _ => Option.none

/-- `+hinted`, with the code table `code.long-ska` read only for the
purity of a direct callee (`pure:(~(got by cod) b)`): `cod b` is that flag,
`none` where `got` crashes.  `none` is a crash. -/
def hinted (cod : Bell → Option Bool) : Nomm → Option Bool
  | Nomm.n0 _ => some false
  | Nomm.n1 _ => some false
  | Nomm.n3 p => hinted cod p
  | Nomm.n4 p => hinted cod p
  | Nomm.mean _ _ _ _ _ => some true
  | Nomm.n12 _ _ => some true
  | Nomm.cons p q => orB (hinted cod p) (hinted cod q)
  | Nomm.n5 p q => orB (hinted cod p) (hinted cod q)
  | Nomm.n6 p q r => orB (hinted cod p) (orB (hinted cod q) (hinted cod r))
  | Nomm.n7 p q => orB (hinted cod p) (hinted cod q)
  | Nomm.n10 _ v q => orB (hinted cod v) (hinted cod q)
  | Nomm.n2 p q info =>
      match info with
      | Option.none => some true
      | some (b, _) => orB ((cod b).map (! ·)) (orB (hinted cod p) (hinted cod q))
  | Nomm.n11s tag q _ => orB (some (hintStatic tag)) (hinted cod q)
  | Nomm.n11d tag h q _ => orB (some (hintDynamic tag)) (orB (hinted cod h) (hinted cod q))

/-- The goal `%pick` into the two blocks that return `0` and `1`, as the
cases `%3` and `%5` make it for `%done`. -/
def doneBlocks : CM Map (Nat × Nat) := do
  let r0 ← re
  let r1 ← re
  let o0 ← emit ⟨[], [Pole.imm (A 0) r0], Termin.don r0⟩
  let o1 ← emit ⟨[], [Pole.imm (A 1) r1], Termin.don r1⟩
  pure (o0, o1)

end Comp
end SkaModel
end Formalization
