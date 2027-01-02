import proofs.Sound.Analysis.Analysis
import proofs.Sound.Analysis.EvalFin
import proofs.Link.Library.CSet
import proofs.Link.State.Inj

/-!
# The abstract evaluator `+ev`, arm by arm, without native jets

A model of the door `+ev` of `nock-compilation.hoon` at `hot = ~`: `+eval` and the arms under it.  Each arm has the
Hoon's name with `ev` before it, and its branches in the Hoon's order.

**What an arm returns.**  The Hoon's `ev-go` and its like, `$@(@ud [* ev-st])`, are `EvRan α`: the run stopped with
some fuel left, or it has a value and the state.  A crash of the Hoon is `none` around it.  `EvR.andThen` is the
Hoon's `=/  x  ...  ?@  x  x  ...`.

**Fuel.**  `+go` takes one from `fel` before anything else, so the calls inside it start with less.  `evGoF` therefore
recurs on a number that is at least `fel`; `evGo` starts it at `fel` itself, and the number runs out only where
`fel` is `0` and the Hoon stops too.

**What is not here.**  With `hot = ~` no arm of the pill runs natively.

* `+peak` (Hoon 2481) asks for a call of a jet.  Its one way to answer `%&` is through `+jet`, which answers `%|` here.
  The values it reads are parts of the subject (`%r`), which cost no fuel, so it gives back the fuel it got and
  `+eval` starts `+go` on the state it has.
* `+jet` (Hoon 2945) leaves only the fuel that reading the battery took: `evJetFuel`.  `+lien` over the paths of the
  battery finds no `%mink`, as `+has:in` of `~` is no, and `+skim` keeps no path, as `+pure` is no.  So the lines from
  `=/  k  (real core zst |)` on are not reached, nor are `+ev-safe`, `+call` and `+ev-pure`.

**The registrations.**  The door reads `reg` in two places: in `+code`, through `+chain-cape`, which is the parameter
`chain` of the door here, and in `+jet`, for the paths of a battery, which do not matter at `hot = ~`.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Ana

open Nock Bake

/-- The key of `mem`: a value and the formula that ran on it. -/
instance : TKey (EvVal × Noun) := ⟨fun p => C p.1.toNoun p.2, fun a b h => by
  simp only [Noun.cell.injEq] at h
  exact Prod.ext (Link.State.EvVal.toNoun_inj h.1) h.2⟩

/-! ## The door and its state -/

/-- The sample of the door, without `hot`; `chain` is `+chain-cape` on the registrations (`none` is a crash). -/
structure EvDoor where
  suk : Sock
  chain : Sock → Option (Option Cape)
  sta : Bool
  src : Noun
  kok : Cape

/-- `+$ev-st`. -/
structure EvSt (M : Type → Type → Type) where
  fel : Nat
  rid : Cape
  cal : M Nat Unit
  fas : List (Sock × Sock)
  faz : M Noun Unit
  mem : M (EvVal × Noun) EvVal
  shy : M Nat Unit

/-- `$@(@ud [* ev-st])`: the run stopped with this fuel left, or it has a value and the state. -/
inductive EvRan (M : Type → Type → Type) (α : Type) where
  | stop (fel : Nat)
  | ran (v : α) (st : EvSt M)

/-- What an arm of the door returns; `none` is a crash. -/
abbrev EvR (M : Type → Type → Type) (α : Type) := Option (EvRan M α)

/-- `=/  x  a  ?@  x  x  (f -.x +.x)`. -/
def EvR.andThen {M : Type → Type → Type} {α β : Type} (a : EvR M α) (f : α → EvSt M → EvR M β) : EvR M β :=
  a.bind fun r => match r with
    | EvRan.stop n => some (EvRan.stop n)
    | EvRan.ran v st => f v st

variable {M : Type → Type → Type} [Treap M]

/-- The state with `c` read of the part of the subject at the axis `a`: `rid (uni:ca rid.st (pat:ca & a))`. -/
def EvSt.read (st : EvSt M) (a : Nat) : Option (EvSt M) :=
  (Ca.pat Cape.yes a).map fun p => { st with rid := Ca.uni st.rid p }

/-! ## `+chain-cape`

The arm is outside the door, and the door reads the registrations through it alone. -/

/-- The inner loop of `+chain-cape`, over the templates at one path: the cape of the first that `bus` fits. -/
def chainTems (bus : Sock) : List Sock → Option (Option Cape)
  | [] => some none
  | Sock.void :: l => chainTems bus l
  | Sock.mk c d :: l => (So.huge (Sock.mk c d) bus).bind fun h => if h then some (some c) else chainTems bus l

/-- The outer loop of `+chain-cape`, over the paths at which the battery is registered. -/
def chainPaths {P : Type} (tems : P → List Sock) (bus : Sock) : List P → Option (Option Cape)
  | [] => some none
  | p :: l => (chainTems bus (tems p)).bind fun r => match r with
    | some c => some (some c)
    | none => chainPaths tems bus l

/-- `+chain-cape` (Hoon 1495): the cape of a template of a registered core that `bus` fits, all of it for a root.
`root` is `~(has by root.reg)`, `batt` the paths of a battery and `tems` the templates of a path, in the order of
`+tap:in`. -/
def chainCape {P : Type} (root : Noun → Bool) (batt : Noun → List P) (tems : P → List Sock) (bus : Sock) :
    Option (Option Cape) :=
  match bus, So.hed bus with
  | Sock.mk c (Noun.cell dh dt), Sock.mk bc (Noun.cell bh bt) =>
    if Ca.all bc = false then some none else
    if (root (C dh dt) && Ca.all c) = true then some (some Cape.yes) else
    chainPaths tems bus (batt (C bh bt))
  | _, _ => some none

/-! ## Values -/

/-- `+cons:ev` (Hoon 2690). -/
def evCons : EvVal → EvVal → EvVal
  | EvVal.konst h, EvVal.konst t => EvVal.konst (C h t)
  | h, t => EvVal.pair h t

/-- `+ev-wide` (Hoon 2242). -/
def evWideMax : Nat := 16777216

/-- The loop of `+wide:ev`: the cells of values of `v` as a tree; where the head alone has more than `big`, the count
of the head. -/
def evWideN (big : Nat) : EvVal → Nat
  | EvVal.pair h t =>
    let n := evWideN big h
    if big < n then n else n + evWideN big t + 1
  | _ => 0

/-- `+wide:ev` (Hoon 2640). -/
def evWide (v : EvVal) : Bool := decide (evWideN evWideMax v ≤ evWideMax)

/-- `+bat:ev` (Hoon 2653): the axis `f` is in the battery of the core at the axis `s`. -/
def evBatAt (s f : Nat) : Bool :=
  let r := peg s 2
  let d := Hoon.metF 0 r
  let e := Hoon.metF 0 f
  if e < d then false else decide (r = f / 2 ^ (e - d))

/-- The loop of `+has:ev` on a sock that is not `%void`. -/
def evHasCD : Cape → Noun → Nat → Bool
  | Cape.yes, d, c => c == 1 || (slot? c d).isSome
  | Cape.no, _, c => c == 1
  | Cape.cell _ _, Noun.atom _, c => c == 1
  | Cape.cell ch ct, Noun.cell dh dt, c =>
    if c = 1 then true else if cap c = 2 then evHasCD ch dh (mas c) else evHasCD ct dt (mas c)

/-- `+has:ev` (Hoon 2730): the sock knows that the subject has the axis `c`.  `+get:ev` (2719) is `slot?`. -/
def EvDoor.has (D : EvDoor) (c : Nat) : Bool :=
  match D.suk with
  | Sock.void => c == 1
  | Sock.mk k d => evHasCD k d c

/-- The loop of `+slot:ev`, at an axis that is not `0`. -/
def EvDoor.slotLoop (D : EvDoor) : EvVal → Nat → EvSt M → EvRan M EvVal
  | EvVal.konst n, b, st =>
    if b = 1 then EvRan.ran (EvVal.konst n) st else
    match slot? b n with
    | none => EvRan.stop st.fel
    | some u => EvRan.ran (EvVal.konst u) st
  | EvVal.pair h t, b, st =>
    if b = 1 then EvRan.ran (EvVal.pair h t) st else
    if cap b = 2 then D.slotLoop h (mas b) st else D.slotLoop t (mas b) st
  | EvVal.rest a, b, st =>
    if b = 1 then EvRan.ran (EvVal.rest a) st else
    let c := peg a b
    if D.has c then EvRan.ran (EvVal.rest c) { st with shy := Treap.ins st.shy (c / 2) }
    else EvRan.stop st.fel

/-- `+slot:ev` (Hoon 2698): the axis `b` of `v`. -/
def EvDoor.slot (D : EvDoor) (v : EvVal) (b : Nat) (st : EvSt M) : EvRan M EvVal :=
  if b = 0 then EvRan.stop st.fel else D.slotLoop v b st

/-- The loop of `+edit:ev`, at an axis that is not `0` (the result there is junk). -/
def EvDoor.editLoop (D : EvDoor) (new : EvVal) (v : EvVal) (b : Nat) (st : EvSt M) : EvRan M EvVal :=
  if _hb : b < 2 then EvRan.ran new st else
  match D.slotLoop v 2 st with
  | EvRan.stop n => EvRan.stop n
  | EvRan.ran l lst =>
    match D.slotLoop v 3 lst with
    | EvRan.stop n => EvRan.stop n
    | EvRan.ran r rst =>
      if cap b = 2 then
        match D.editLoop new l (mas b) rst with
        | EvRan.stop n => EvRan.stop n
        | EvRan.ran e est => EvRan.ran (evCons e r) est
      else
        match D.editLoop new r (mas b) rst with
        | EvRan.stop n => EvRan.stop n
        | EvRan.ran e est => EvRan.ran (evCons l e) est
termination_by b
decreasing_by all_goals exact mas_lt b (by omega)

/-- `+edit:ev` (Hoon 2907): `v` with `new` at the axis `b`. -/
def EvDoor.edit (D : EvDoor) (v : EvVal) (b : Nat) (new : EvVal) (st : EvSt M) : EvRan M EvVal :=
  if b = 0 then EvRan.stop st.fel else D.editLoop new v b st

/-! ## What may be read -/

/-- The loop of `+built:ev` over a provenance and the cape of the sock there. -/
def evBuiltLoop : Noun → Cape → Bool
  | _, Cape.no => false
  | Noun.atom q, _ => q == 0
  | Noun.cell l r, c => evBuiltLoop l (Ca.hed c) || evBuiltLoop r (Ca.tel c)

/-- `+built:ev` (Hoon 2879): the subject at the axis `a` is a cell in every run of the caller, as its provenance is
that of a cell with a constant of the caller's code under it. -/
def EvDoor.built (D : EvDoor) (a : Nat) : Option Bool :=
  match Pi.slot D.src a with
  | Noun.atom _ => some false
  | Noun.cell l r => (So.pull D.suk a).map fun s =>
    match s with
    | Sock.void => false
    | Sock.mk c _ => evBuiltLoop (C l r) c

/-- The walk of `+code:ev` from the subject down to the axis: `n` is where it is and `r` is what is left of the axis.
`up` is the whole loop again at another axis.  At `r = 0` the result is junk. -/
def EvDoor.codeWalk (D : EvDoor) (cal : M Nat Unit) (up : Nat → Option Bool) (n r : Nat) : Option Bool :=
  (So.pull D.suk n).bind fun s => (D.chain s).bind fun t =>
  (match t with
    | none => some false
    | some c => (Ca.lot c r).map Ca.all).bind fun inTem =>
  if inTem then some true else
  if Treap.has cal n then
    if _h : r < 2 then up (peg n 3) else
    if cap r = 2 then some true else D.codeWalk cal up (peg n 3) (mas r)
  else
    if _h : r < 2 then some false else D.codeWalk cal up (peg n (cap r)) (mas r)
termination_by r
decreasing_by all_goals exact mas_lt r (by omega)

/-- `+code:ev` with at most `g` restarts. -/
def EvDoor.codeF (D : EvDoor) (cal : M Nat Unit) : Nat → Nat → Option Bool
  | 0, a => D.codeWalk cal (fun _ => none) 1 a
  | g + 1, a => D.codeWalk cal (D.codeF cal g) 1 a

/-- More than any member of a set of axes. -/
def evAbove (cal : M Nat Unit) : Nat := (Treap.tap cal).foldl (fun n p => max n (p.1 + 1)) 0

/-- `+code:ev` (Hoon 2843): the subject at the axis `a` is code.  It starts again only at a member of `cal`, each time
at a larger axis, so as many restarts as the largest member are enough. -/
def EvDoor.code (D : EvDoor) (a : Nat) (cal : M Nat Unit) : Option Bool := D.codeF cal (evAbove cal) a

/-- `+real:ev` (Hoon 2790): `v` as a noun, where the run may read it. -/
def EvDoor.real (D : EvDoor) : EvVal → EvSt M → Bool → EvR M Noun
  | EvVal.konst n, st, _ => some (EvRan.ran n st)
  | EvVal.pair h t, st, cod =>
    if st.fel = 0 then some (EvRan.stop 0) else
    (D.real h { st with fel := st.fel - 1 } cod).andThen fun h hst =>
    (D.real t hst cod).andThen fun t tst => some (EvRan.ran (C h t) tst)
  | EvVal.rest a, st, cod =>
    (if D.sta || cod then some true else
      (D.code a st.cal).map fun c => c || decide (Pi.slot D.src a = A 0)).bind fun may =>
    if may = false then some (EvRan.stop st.fel) else
    (So.pull D.suk a).bind fun s =>
    match s with
    | Sock.void => some (EvRan.stop st.fel)
    | Sock.mk c d => if Ca.all c = false then some (EvRan.stop st.fel) else (st.read a).map fun st => EvRan.ran d st

/-- `+flag:ev` (Hoon 2824): `v` as a noun, for a test that picks a branch. -/
def EvDoor.flag (D : EvDoor) (v : EvVal) (st : EvSt M) : EvR M Noun :=
  (D.real v st false).bind fun z =>
  match z, v with
  | EvRan.stop n, EvVal.rest a =>
    (if D.sta then some true else
      (D.code a st.cal).map fun c => c || decide (Pi.slot D.src a = A 0)).bind fun known =>
    if known then some (EvRan.stop n) else
    (Ca.lot D.kok a).bind fun k =>
    if Ca.all k = false then some (EvRan.stop n) else
    (So.pull D.suk a).bind fun s =>
    match s with
    | Sock.mk c (Noun.atom b) =>
      if Ca.all c = true ∧ (b = 0 ∨ b = 1) then (st.read a).map fun st => EvRan.ran (A b) st
      else some (EvRan.stop n)
    | _ => some (EvRan.stop n)
  | z, _ => some z

/-- `+cell:ev` (Hoon 2859): whether `v` is a cell.  Where the Hoon answers `~` this stops with the fuel of `st`, which
is what `+go` makes of it. -/
def EvDoor.cell (D : EvDoor) (v : EvVal) (st : EvSt M) : EvR M Bool :=
  match v with
  | EvVal.konst n => some (EvRan.ran (isCellN n) st)
  | EvVal.pair _ _ => some (EvRan.ran true st)
  | EvVal.rest a => (D.built a).bind fun b =>
    if b then some (EvRan.ran true st) else
    (D.real v st false).map fun z =>
    match z with
    | EvRan.stop _ => EvRan.stop st.fel
    | EvRan.ran z zst => EvRan.ran (isCellN z) zst

/-- `+shape:ev` (Hoon 2897): whether `v` is a cell, where that is known without reading it. -/
def EvDoor.shape (D : EvDoor) : EvVal → Option (Option Bool)
  | EvVal.konst n => some (some (isCellN n))
  | EvVal.pair _ _ => some (some true)
  | EvVal.rest a => (D.built a).map fun b => if b then some true else none

/-- `+jet:ev` (Hoon 2945) at `hot = ~`: always `%|`, with the fuel left where the battery was read, and with the fuel
of `st` where the core has none. -/
def EvDoor.jetFuel (D : EvDoor) (core : EvVal) (st : EvSt M) : Option Nat :=
  match D.slot core 2 st with
  | EvRan.stop _ => some st.fel
  | EvRan.ran b bst => (D.real b bst true).map fun z =>
    match z with
    | EvRan.stop n => n
    | EvRan.ran _ zst => zst.fel

/-! ## The product that stands for the call -/

/-- `+last:ev` (Hoon 2773): the axis of the last atom that a sock at the axis `a` knows, the tail first. -/
def evLast : Cape → Noun → Nat → Option Nat
  | Cape.no, _, _ => none
  | Cape.yes, Noun.atom _, a => some a
  | Cape.cell _ _, Noun.atom _, _ => none
  | Cape.yes, Noun.cell _ t, a => evLast Cape.yes t (peg a 3)
  | Cape.cell ch ct, Noun.cell h t, a =>
    match evLast ct t (peg a 3) with
    | some r => some r
    | none => evLast ch h (peg a 2)

/-- The loop of `+firm:ev` over the axes of `shy`. -/
def EvDoor.firmLoop (D : EvDoor) (st : EvSt M) : List Nat → Cape → Option (Option Cape)
  | [], pin => some (some pin)
  | i :: l, pin =>
    (Ca.lot st.rid i).bind fun r =>
    (if r ≠ Cape.no then some true else if Pi.slot D.src i = A 0 then some true else D.built i).bind fun free =>
    if free then D.firmLoop st l pin else
    (So.pull D.suk i).bind fun s =>
    match s with
    | Sock.void => some none
    | Sock.mk c d =>
      match evLast c d i with
      | none => some none
      | some a => (D.code a st.cal).bind fun cd =>
        if cd = false then some none else
        (Ca.pat Cape.yes a).bind fun p => D.firmLoop st l (Ca.uni pin p)

/-- `+firm:ev` (Hoon 2753): what a fold pins, if all it has to pin may be pinned. -/
def EvDoor.firm (D : EvDoor) (st : EvSt M) : Option (Option Cape) :=
  D.firmLoop st ((Treap.tap st.shy).map Prod.fst) st.rid

/-! ## The run -/

/-- `?=(hint-run b)` (Hoon 1228): the hints that a run goes through.  At any other it stops. -/
def evHintRun (b : Nat) : Bool := hintFree b || b == 0x73736f74

/-- The `%11` case of `+go` with a clue, once the clue is the value `x` (Hoon 2611 to 2635); `run` is the hinted
formula on the same subject. -/
def EvDoor.hint (D : EvDoor) (tag : Nat) (s : EvVal) (c : Noun) (run : EvSt M → EvR M EvVal) (x : EvVal)
    (xst : EvSt M) : EvR M EvVal :=
  if tag = Tag.memo then
    match Treap.get xst.mem (s, c) with
    | some u => some (EvRan.ran u xst)
    | none => (run xst).andThen fun y yst => some (EvRan.ran y { yst with mem := Treap.put yst.mem (s, c) y })
  else
    (run xst).andThen fun y yst =>
    if tag ≠ Tag.fast then some (EvRan.ran y yst) else
    (evSockOf D.suk y).bind fun cor =>
    let bat := evBat cor
    if (match bat with | some b => Treap.has yst.faz b | none => false) = true then some (EvRan.ran y yst) else
    if (evWide x && evWide y) = false then some (EvRan.stop yst.fel) else
    (evSockOf D.suk x).map fun clue =>
      EvRan.ran y { yst with
        faz := match bat with | some b => Treap.ins yst.faz b | none => yst.faz
        fas := (clue, cor) :: yst.fas }

/-- `+go:ev` (Hoon 2496): `.*(s f)`.  The first number is at least `fel`. -/
def EvDoor.goF (D : EvDoor) : Nat → EvVal → Noun → EvSt M → EvR M EvVal
  | 0, _, _, _ => some (EvRan.stop 0)
  | g + 1, s, f, st0 =>
    if st0.fel = 0 then some (EvRan.stop 0) else
    let st : EvSt M := { st0 with fel := st0.fel - 1 }
    match f with
    | Noun.atom _ => some (EvRan.stop st.fel)
    | Noun.cell (Noun.cell p q) t =>
      (D.goF g s (C p q) st).andThen fun h hst =>
      (D.goF g s t hst).andThen fun t tst => some (EvRan.ran (evCons h t) tst)
    | Noun.cell (Noun.atom 0) (Noun.atom b) => some (D.slot s b st)
    | Noun.cell (Noun.atom 1) c => some (EvRan.ran (EvVal.konst c) st)
    | Noun.cell (Noun.atom 2) (Noun.cell b c) =>
      (D.goF g s b st).andThen fun x xst =>
      (D.goF g s c xst).andThen fun y yst =>
      (D.real y yst true).andThen fun z zst =>
      D.goF g x z (match x, y with
        | EvVal.rest a, EvVal.rest e => if evBatAt a e then { zst with cal := Treap.ins zst.cal a } else zst
        | _, _ => zst)
    | Noun.cell (Noun.atom 3) b =>
      (D.goF g s b st).andThen fun x xst =>
      (D.cell x xst).andThen fun c cst => some (EvRan.ran (EvVal.konst (A (if c then 0 else 1))) cst)
    | Noun.cell (Noun.atom 4) b =>
      (D.goF g s b st).andThen fun x xst =>
      (D.real x xst false).andThen fun z zst =>
      match z with
      | Noun.cell _ _ => some (EvRan.stop zst.fel)
      | Noun.atom n => some (EvRan.ran (EvVal.konst (A (n + 1))) zst)
    | Noun.cell (Noun.atom 5) (Noun.cell b c) =>
      (D.goF g s b st).andThen fun x xst =>
      (D.goF g s c xst).andThen fun y yst =>
      if x = y then some (EvRan.ran (EvVal.konst (A 0)) yst) else
      (D.shape x).bind fun sx => (D.shape y).bind fun sy =>
      if (match sx, sy with | some p, some q => p != q | _, _ => false) = true then
        some (EvRan.ran (EvVal.konst (A 1)) yst) else
      (D.real x yst false).andThen fun p pst =>
      (D.real y pst false).andThen fun q qst =>
      some (EvRan.ran (EvVal.konst (A (if p = q then 0 else 1))) qst)
    | Noun.cell (Noun.atom 6) (Noun.cell b (Noun.cell c d)) =>
      (D.goF g s b st).andThen fun x xst =>
      (D.flag x xst).andThen fun z zst =>
      match z with
      | Noun.atom 0 => D.goF g s c zst
      | Noun.atom 1 => D.goF g s d zst
      | _ => some (EvRan.stop zst.fel)
    | Noun.cell (Noun.atom 7) (Noun.cell b c) =>
      (D.goF g s b st).andThen fun x xst => D.goF g x c xst
    | Noun.cell (Noun.atom 8) (Noun.cell b c) =>
      (D.goF g s b st).andThen fun x xst => D.goF g (evCons x s) c xst
    | Noun.cell (Noun.atom 9) (Noun.cell (Noun.atom b) c) =>
      (D.goF g s c st).andThen fun x xst =>
      (D.jetFuel x xst).bind fun n =>
      EvR.andThen (some (D.slot x b { xst with fel := n })) fun y yst =>
      (D.real y yst true).andThen fun z zst =>
      D.goF g x z (match x with
        | EvVal.rest a => { zst with cal := Treap.ins zst.cal a }
        | _ => zst)
    | Noun.cell (Noun.atom 10) (Noun.cell (Noun.cell (Noun.atom b) c) d) =>
      (D.goF g s c st).andThen fun x xst =>
      (D.goF g s d xst).andThen fun y yst => some (D.edit y b x yst)
    | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom b) c) =>
      if evHintRun b = false then some (EvRan.stop st.fel) else D.goF g s c st
    | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom b) d) c) =>
      if evHintRun b = false then some (EvRan.stop st.fel) else
      (D.goF g s d st).andThen fun x xst => D.hint b s c (D.goF g s c) x xst
    | _ => some (EvRan.stop st.fel)

/-- `+go:ev`. -/
def EvDoor.go (D : EvDoor) (s : EvVal) (f : Noun) (st : EvSt M) : EvR M EvVal := D.goF st.fel s f st

/-- The state that `+eval` starts with (Hoon 2458). -/
def EvSt.init (fel : Nat) (cor : Bool) : EvSt M :=
  ⟨fel, Cape.no, if cor then Treap.ins Treap.empty 1 else Treap.empty, [], Treap.empty, Treap.empty, Treap.empty⟩

/-- **`+eval:ev`** (Hoon 2453) at `hot = ~`: `.*(suk fol)` in at most `fel` steps. -/
def EvDoor.eval (M : Type → Type → Type) [Treap M] (D : EvDoor) (fol : Noun) (fel : Nat) (cor : Bool) :
    Option EvEnd :=
  (D.go (EvVal.rest 1) fol (EvSt.init fel cor : EvSt M)).bind fun r =>
  match r with
  | EvRan.stop n => some (EvEnd.fail (fel - n))
  | EvRan.ran v rst =>
    (D.real v rst false).bind fun z =>
    match z with
    | EvRan.stop _ =>
      if evWide v = false then some (EvEnd.fail (fel - rst.fel)) else
      (evSockOf D.suk v).map fun sok =>
        EvEnd.part v sok (evSpringOf v) rst.rid rst.fas (fel - rst.fel)
    | EvRan.ran n zst =>
      (D.firm zst).map fun pin =>
      match pin with
      | none => EvEnd.fail (fel - zst.fel)
      | some pin => EvEnd.full n pin zst.fas (fel - zst.fel)

end Ana
end SkaModel
end Formalization
