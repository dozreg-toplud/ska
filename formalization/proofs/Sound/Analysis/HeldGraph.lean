import proofs.Sound.Analysis.BakeGraph

/-!
# What a caller holds: `+heft`, `+heft-sites`, `+held-graph`

A model of the arms of `desk/lib/nock-compilation.hoon` under the heading "What a caller holds", arm by arm:
`+slot-held` (`slotHeld`), `+meet-held` (`meetHeld`), `+cut-held` (`cutHeld`, with its inner trap `stripHeld`),
`+edit-held` (`editHeld`), `+heft-konst` (`heftKonst`), `+heft` (`heft`), `+heft-sites` (`heftSites`),
`+held-graph` (`heldGraph`: the gate of its `roll` is `heldStep`, its queue is `heldLoop`, with fuel), and the
write of `held.lon` in `+ska-poke` (`heldAdd`).

A cape is read here as what the code that made a noun holds of it in registers of their own: a cell where the
noun was assembled or is a cell of a constant, `|` where it is held whole or is an atom, `&` for a crash.  The
pass keeps two capes per function: what every call site holds of its subject (`hel`), and what every call site
makes anew for the call (`fre`: a cons or an edit in the argument itself, not a part of the caller's own
subject).  Nothing but the shape of a function's subject is chosen by them (`+msg-need-ord`, `+held-out`), and
no law of the proof reads them as a fact about the callers.

Maps are the treaps of `Analysis.lean`, as in `BakeGraph.lean`.  The memo hints `~+` and the jet hints `~%` have
no counterpart.

Crash sites (each is `none` here, at the same place):
* `+slot-held`: `(cap axe)` at the axis 0 on a cell.  `+heft` tests the axis 0 before it calls the arm, so
  `heft` never meets it (`slotHeld_some`).
* `+edit-held`: `(cap axe)` at the axis 0.  The axis of a `%10` is not 0 in a nomm that `fol-loop` made
  (`NoAx0`, `DatFacts.lean`).
* the queue of `+held-graph` has a fuel: `none` when it runs out.  That it does not is `HeldHalt.lean`.
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Held

variable {M : Type → Type → Type} [Treap M]

/-! ## Capes of what is held -/

/-- **`+slot-held`**: the part of `c` at `axe`; under an atom of the cape, that atom. -/
def slotHeld : Cape → Nat → Option Cape
  | Cape.cell h t, axe =>
    if axe = 1 then some (Cape.cell h t)
    else if axe = 0 then none
    else if cap axe = 2 then slotHeld h (mas axe) else slotHeld t (mas axe)
  | c, _ => some c

/-- **`+meet-held`**: what both hold; a crash holds what the other does. -/
def meetHeld : Cape → Cape → Cape
  | Cape.yes, b => b
  | a, Cape.yes => a
  | Cape.no, _ => Cape.no
  | _, Cape.no => Cape.no
  | Cape.cell ah at', Cape.cell bh bt => Cape.cell (meetHeld ah bh) (meetHeld at' bt)

/-- The inner trap of `+cut-held`: the cells of `h`, with `|` at every leaf. -/
def stripHeld : Cape → Cape
  | Cape.cell h t => Cape.cell (stripHeld h) (stripHeld t)
  | _ => Cape.no

/-- **`+cut-held`**: what the sites so far hold (`old`), cut by one more site (`h`).  A crash of `h` leaves
`old` as it is; a crash of `old` gives way to what `h` holds, without the crashes of `h`. -/
def cutHeld : Cape → Cape → Cape
  | old, Cape.yes => old
  | Cape.yes, h => stripHeld h
  | Cape.no, _ => Cape.no
  | _, Cape.no => Cape.no
  | Cape.cell oh ot, Cape.cell hh ht => Cape.cell (cutHeld oh hh) (cutHeld ot ht)

/-- **`+edit-held`**: `rec` with `don` put at `axe`; an atom of the cape on the way stands for both of its
halves.  `none` is the crash of `(cap 0)`. -/
def editHeld (rec : Cape) (axe : Nat) (don : Cape) : Option Cape :=
  if _h1 : axe = 1 then some don
  else if _h0 : axe = 0 then none
  else if cap axe = 2 then (editHeld (Ca.hed rec) (mas axe) don).map fun x => Cape.cell x (Ca.tel rec)
  else (editHeld (Ca.tel rec) (mas axe) don).map fun x => Cape.cell (Ca.hed rec) x
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-! ## `+heft-konst`, `+heft`, `+heft-sites` -/

/-- **`+heft-konst`**: what a constant holds: its own shape, a cell at every cell of the noun down to the depth
5 (`d` counts from 0, so six levels of cells), `|` at an atom and below that depth.  It has no `&`. -/
def heftKonst : Noun → Nat → Cape
  | Noun.atom _, _ => Cape.no
  | Noun.cell h t, d => if d > 5 then Cape.no else Cape.cell (heftKonst h (d + 1)) (heftKonst t (d + 1))

/-- **`+heft`**: what a formula holds of its product, given what is held of its subject (`sub`).  A cons makes
a cell; a fetch hands on the part of the subject (`&` at the axis 0, a crash); a constant holds its own shape
(`+heft-konst`); a fork holds what both branches do; an edit holds the cell along its axis.  Everything else (a
call, an increment, a test, a scry) holds its product whole: `|`. -/
def heft : Nomm → Cape → Option Cape
  | Nomm.n0 p, sub => if p = 0 then some Cape.yes else slotHeld sub p
  | Nomm.n1 c, _ => some (heftKonst c 0)
  | Nomm.cons p q, sub => (heft p sub).bind fun a => (heft q sub).map fun b => Cape.cell a b
  | Nomm.n6 _ q r, sub => (heft q sub).bind fun a => (heft r sub).map fun b => meetHeld a b
  | Nomm.n7 p q, sub => (heft p sub).bind fun s => heft q s
  | Nomm.n10 a v q, sub => (heft q sub).bind fun rec => (heft v sub).bind fun don => editHeld rec a don
  | Nomm.n11s _ q _, sub => heft q sub
  | Nomm.n11d _ _ q _, sub => heft q sub
  | Nomm.mean _ _ q _ _, sub => heft q sub
  | Nomm.n2 _ _ _, _ => some Cape.no
  | Nomm.n3 _, _ => some Cape.no
  | Nomm.n4 _, _ => some Cape.no
  | Nomm.n5 _ _, _ => some Cape.no
  | Nomm.n12 _ _, _ => some Cape.no

/-- **`+heft-sites`**: the direct calls of a function's code, each with what the function holds of the callee's
subject at the call (`h`) and what of that it makes anew for the call (`f`).  `hub` is what is held of the subject
at the place (`own` at the root, and the `+heft` of `p` under a `[%7 p q]`); `fub` is what the formula made anew
since the function began (`|` at the root: nothing of the function's own subject); `out` is the list so far, which
a site is put in front of.  A call that is memoized by its whole subject (the key is a cell) hands the subject on
whole: `|` twice.  The trap of a `%mean` is a site. -/
def heftSites : Nomm → Cape → Cape → List (Bell × Cape × Cape) → Option (List (Bell × Cape × Cape))
  | Nomm.cons p q, hub, fub, out => (heftSites p hub fub out).bind fun o => heftSites q hub fub o
  | Nomm.n0 _, _, _, out => some out
  | Nomm.n1 _, _, _, out => some out
  | Nomm.n3 p, hub, fub, out => heftSites p hub fub out
  | Nomm.n4 p, hub, fub, out => heftSites p hub fub out
  | Nomm.n5 p q, hub, fub, out => (heftSites p hub fub out).bind fun o => heftSites q hub fub o
  | Nomm.n6 p q r, hub, fub, out =>
    (heftSites p hub fub out).bind fun o => (heftSites q hub fub o).bind fun o' => heftSites r hub fub o'
  | Nomm.n7 p q, hub, fub, out =>
    (heftSites p hub fub out).bind fun o => (heft p hub).bind fun h => (heft p fub).bind fun f => heftSites q h f o
  | Nomm.n10 _ v q, hub, fub, out => (heftSites v hub fub out).bind fun o => heftSites q hub fub o
  | Nomm.n12 p q, hub, fub, out => (heftSites p hub fub out).bind fun o => heftSites q hub fub o
  | Nomm.n2 p q info, hub, fub, out =>
    (heftSites p hub fub out).bind fun o => (heftSites q hub fub o).bind fun o' =>
      match info with
      | none => some o'
      | some (b, some (Noun.cell _ _), _) => some ((b, Cape.no, Cape.no) :: o')
      | some (b, _, _) => (heft p hub).bind fun h => (heft p fub).map fun f => (b, h, f) :: o'
  | Nomm.n11s _ q _, hub, fub, out => heftSites q hub fub out
  | Nomm.n11d _ h q _, hub, fub, out => (heftSites h hub fub out).bind fun o => heftSites q hub fub o
  | Nomm.mean p b q _ _, hub, fub, out =>
    (heftSites p hub fub out).bind fun o => (heft p hub).bind fun h => (heft p fub).bind fun f =>
      heftSites q hub fub ((b, h, f) :: o)

/-! ## `+held-graph` -/

/-- The gate of the `roll` of `+held-graph` over the sites of one function: the callee of a site enters with
what the site holds and makes anew, or is cut by it (`+cut-held`, each cape by its own).  It is put on `changed`
when its entry is new or what the sites hold of it moved; when only what they make anew moved, the entry is
written and the callee is not queued (what a site makes anew does not depend on its function's callers).  The
root keeps its `[| |]`. -/
def heldStep (root : Bell) (acc : List Bell × M Bell (Cape × Cape)) (s : Bell × Cape × Cape) :
    List Bell × M Bell (Cape × Cape) :=
  if s.1 = root then acc else
  let old := Treap.get acc.2 s.1
  let new : Cape × Cape := match old with
    | none => s.2
    | some o => (cutHeld o.1 s.2.1, cutHeld o.2 s.2.2)
  if some new = old then acc else
  match old with
  | some o => if new.1 = o.1 then (acc.1, Treap.put acc.2 s.1 new) else (s.1 :: acc.1, Treap.put acc.2 s.1 new)
  | none => (s.1 :: acc.1, Treap.put acc.2 s.1 new)

/-- The queue of `+held-graph`, with fuel: a bell with no entry in `baked` is dropped; the sites of the others
are read under what the bell holds now (and `|` for what it made anew), and the callees that moved are queued
behind the rest. -/
def heldLoop (root : Bell) (baked : M Bell (Bake.VarEntry M)) :
    Nat → List Bell → M Bell (Cape × Cape) → Option (M Bell (Cape × Cape))
  | 0, _, _ => none
  | _ + 1, [], hel => some hel
  | n + 1, i :: t, hel =>
    match Treap.get baked i with
    | none => heldLoop root baked n t hel
    | some ent =>
      (heftSites ent.nomm (Treap.gut hel i (Cape.no, Cape.no)).1 Cape.no []).bind fun sites =>
        let r := sites.foldl (heldStep root) ([], hel)
        heldLoop root baked n (t ++ r.1) r.2

/-- **`+held-graph`**: for the variants of a poke, what every call site holds of each one's subject and what
every call site makes anew of it, from the root down.  The root holds its subject whole. -/
def heldGraph (root : Bell) (baked : M Bell (Bake.VarEntry M)) (n : Nat) : Option (M Bell (Cape × Cape)) :=
  heldLoop root baked n [root] (Treap.put Treap.empty root (Cape.no, Cape.no))

/-- **The write of `held.lon`** in `+ska-poke`: the bells that are new in the poke get what `+held-graph` found
for them, where what the sites hold is a cell. -/
def heldAdd (helds : M Bell (Cape × Cape)) (newCode : M Bell (Bake.VarEntry M)) (held : M Bell (Cape × Cape)) :
    M Bell (Cape × Cape) :=
  (Treap.rap newCode).foldl (fun acc e =>
    match Treap.gut helds e.1 (Cape.no, Cape.no) with
    | (Cape.cell h t, f) => Treap.put acc e.1 (Cape.cell h t, f)
    | _ => acc) held

end Held

end SkaModel
end Formalization
