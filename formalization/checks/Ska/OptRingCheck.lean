import lemmas.Compiler.OptLinkTotalReadsCheck
import lemmas.Ska.CompRingSem
import checks.Ska.OptRingData

/-!
# Statement (M) executed: the model of `+optimize` and ring erasure (track O1, TEST ONLY)

(M): for two straights with uniform rings that are equal after ring erasure, the model
`Opt.optimizeF` answers on both or on neither and the two outputs are equal after erasure.
Here the model runs (on the list map `LM`, `+alias` choosing the head, `+switch-chains` with
fuel 30: `ReadsCheck.P0`) on the 273 ringed straights of the registered corpus that
`tools/hoon/optringdump.hoon` prints (of 463 ringed among 1,076 in `mono.cache` and
`nary.cache` after the last poke: those whose blocks jam to at most 1,500 bytes once every bell
is replaced by its mug; data `OptRingData.lean`, MANIFEST row `optringdata`), and on two twins of
each: the ring-erased one and the one with the ring `[/x 2]` at every callee.

* `okErase`, `okRinged`: the model answers on the straight and on the twin, and the outputs
  are equal after erasure (compared block by block, sorted by label).
* `okPill`: the model's output is the pill's (the dumped blocks of `(optimize s)`), block by
  block.  The model here is not the pill's in two respects (the fold order of `LM` is not the
  treap's, and `+alias` picks the head of its list, not the first of the treap's `+rep`), so
  this is a check beyond (M); it holds at the cases counted below.
* Liveness: `nonUni`, a pair that is equal after erasure and NOT uniform (one callee with a ring
  in one block and none in another), on which (M) FAILS: `+remove-useless-branching` merges the
  two branches of the erased twin (its blocks `1` and `2` are equal) and not those of the ringed
  one.
-/

namespace Formalization
namespace SkaModel
namespace OptRingCheck

open Nock Compiler Compiler.OptDec Opt Comp

/-- A noun in Polish notation (`c` a cell, a decimal an atom, joined by `.`). -/
def nounOf (s : String) : Noun :=
  match (s.splitOn ".").foldr (fun t (st : List Noun) =>
      if t = "c" then (match st with | a :: b :: r => C a b :: r | r => r) else A t.toNat! :: st) [] with
  | [n] => n
  | _ => A 0

def blocksOf (s : String) : List (Nat × Blob) :=
  listDec (fun p => (atomOf (hd p), blobDec (tl p))) (nounOf s)

def sorted (l : List (Nat × Blob)) : List (Nat × Blob) := l.mergeSort fun a b => a.1 ≤ b.1

def norm (m : LM Blob) : List (Nat × Blob) :=
  sorted ((MapKeys.keys m).filterMap fun k => (HoonMap.get m k).map fun b => (k, b))

def mapB (f : Blob → Blob) (l : List (Nat × Blob)) : List (Nat × Blob) := l.map fun p => (p.1, f p.2)

/-- A ring at every callee: the second ringed twin. -/
def ringP : Pole → Pole
  | Pole.cal a v d => Pole.caf a v d ⟨[120], 2⟩
  | Pole.csl a s d => Pole.csf a s d ⟨[120], 2⟩
  | p => p

def ringT : Termin → Termin
  | Termin.jmp a v => Termin.jmf a v ⟨[120], 2⟩
  | Termin.jsp a s => Termin.jsf a s ⟨[120], 2⟩
  | t => t

def ringB (b : Blob) : Blob := ⟨b.par, (b.body.map eraseP).map ringP, ringT (eraseT b.fin)⟩

def run (nargs : Nat) (l : List (Nat × Blob)) : Option (List (Nat × Blob)) :=
  (optimizeF 200 ReadsCheck.P0 (⟨NeedOrd.this, nargs, ⟨l⟩⟩ : Straight LM)).map fun s => norm s.blocks

/-- (M) at the twin `f` of the straight: both answer, equal after erasure. -/
def okTwin (f : Blob → Blob) (nargs : Nat) (l : List (Nat × Blob)) : Bool :=
  match run nargs l, run nargs (mapB f l) with
  | some t, some t' => mapB eraseB t == mapB eraseB t'
  | _, _ => false

def hasRing (l : List (Nat × Blob)) : Bool := l.any fun p => eraseB p.2 != p.2

def data : List (Nat × List (Nat × Blob) × List (Nat × Blob)) :=
  OptRingData.cases.map fun c => (c.2.1, blocksOf c.2.2.1, blocksOf c.2.2.2)

def count (p : Nat × List (Nat × Blob) × List (Nat × Blob) → Bool) : Nat := (data.filter p).length

-- 273 straights, each with a ring op; the model answers on all
#guard (data.length, count fun c => hasRing c.2.1, count fun c => (run c.1 c.2.1).isSome) == (273, 273, 273)
-- (M) against the ring-erased twin and against the twin with a ring at every callee
-- No straight of the corpus holds a `%lti` end before `+optimize` (the premise `NoLti` of
-- statement (R); track O2).  The outputs do: `+switch-chains` makes them.
#guard (count fun c => c.2.1.all fun p => finPlain p.2.fin) == 273
#guard (count fun c => c.2.2.all fun p => finPlain p.2.fin) < 273

#guard (count fun c => okTwin eraseB c.1 c.2.1) == 273
#guard (count fun c => okTwin ringB c.1 c.2.1) == 273
-- the model's output is the pill's, block by block
#guard (count fun c => run c.1 c.2.1 == some (sorted c.2.2)) == 273
-- the optimizer changes every one of them (the check is not of the identity)
#guard (count fun c => (run c.1 c.2.1).map (mapB eraseB) != some (mapB eraseB (sorted c.2.1))) == 273

/-- **Liveness: a pair that is not uniform.**  The callee `b` has a ring in block `1` and none
in block `2`; the two blocks are equal after erasure only. -/
def nonUni : List (Nat × Blob) :=
  let b : Bell := bellDec (C (C (A 1) (A 0)) (C (A 7) (A 0)))
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩),
   (1, ⟨[], [Pole.caf b [0] 1 ⟨[120], 2⟩], Termin.don 1⟩),
   (2, ⟨[], [Pole.cal b [0] 1], Termin.don 1⟩)]

-- the model answers on both, and (M) FAILS: the erased twin loses its branch, the ringed one keeps it
#guard (run 1 nonUni).isSome && (run 1 (mapB eraseB nonUni)).isSome && !okTwin eraseB 1 nonUni
#guard ((run 1 nonUni).map List.length, (run 1 (mapB eraseB nonUni)).map List.length) == (some 3, some 1)

end OptRingCheck
end SkaModel
end Formalization
