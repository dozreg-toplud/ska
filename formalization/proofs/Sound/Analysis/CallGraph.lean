import proofs.Sound.Analysis.FolLoopSound

/-!
# The call graph: the memo, recursive calls, patched products, convergence

Models of the arms of `nock-compilation.hoon` that answer a direct call in
`fol-loop` (the `resolve` loop of `+run`), arm by arm:
`+patch-prod`, `+msg-anno`, `+msg-sock`, `+cape-size`, `+he-sock`, `+git:mi`,
`+recursive-call`, `+git-g`.  Maps are given as lists in the order of
`~(tap by ...)`, and the call graph as a function with the bunt of `datum` as
default (`+git-g`).

`Datum` is `+$datum` without `callees` and `area`, which record the graph and
the location of the code and feed nothing that the proofs read.

What an entry of the table may answer is at the end of
the file (`Answers`, `CodeHas`, `answers_code`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Products -/

/-- The cons of two patched halves in `+patch-prod`: `+knit-fold:so` with `+cons:pi`. -/
def foldAnno (h t : Anno) : Anno := ⟨So.knitFold h.sock t.sock, Pi.cons h.src t.src⟩

/-- `+patch-prod`: the product of a function, with the provenance of its parts
in the function's subject, carried over to the subject sock `new`: a part
that comes from an axis of the subject is what `new` knows there; a part that
does not come from the subject stays.  `+pull:so` is called on an axis that is
not `0`, where it does not crash.

The halves are consed with `+knit-fold:so`: a part whose provenance is a cell need not be a cell on the new
subject (the function may return an atom of the subject there), so two halves of which nothing is known make
`|`, not `[| |]`. -/
def patchProd (s : Sock) (src : Noun) (new : Sock) : Anno :=
  if src = A 0 then ⟨s, src⟩ else
  if s = Sock.void then ⟨s, src⟩ else
  match src with
  | Noun.atom a => ⟨(So.pull new a).getD Sock.void, src⟩
  | Noun.cell h t => foldAnno (patchProd (So.hed s) h new) (patchProd (So.tel s) t new)

/-- `+msg-sock`: the most specific generalization of two socks.  `none` is a
crash of the Hoon, on a cape that is a cell over atom data (`-.data`). -/
def msgSock (a b : Sock) : Option Sock :=
  if a = b then some a else
  match a, b with
  | Sock.void, b => some b
  | a, Sock.void => some a
  | Sock.mk (Cape.cell ah aT) (Noun.cell ad1 ad2), Sock.mk (Cape.cell bh bT) (Noun.cell bd1 bd2) =>
    (msgSock (Sock.mk ah ad1) (Sock.mk bh bd1)).bind fun h =>
    (msgSock (Sock.mk aT ad2) (Sock.mk bT bd2)).map fun t => So.knitFold h t
  | Sock.mk (Cape.cell _ _) _, Sock.mk (Cape.cell _ _) _ => none
  | Sock.mk _ _, Sock.mk _ _ => some Sock.dunno

/-- `+msg-anno`: the most specific generalization of two products, which the
entry of a function whose product changed already takes in place of
`+double-int` (to converge faster). -/
def msgAnno (a b : Anno) : Anno :=
  if a = b then a else
  match a, b with
  | ⟨Sock.void, _⟩, b => b
  | a, ⟨Sock.void, _⟩ => a
  | ⟨Sock.mk (Cape.cell ah aT) da, ra⟩, ⟨Sock.mk (Cape.cell bh bT) db, rb⟩ =>
    -- as in `+double-int`: `[| |]` is claimed only when neither side has provenance
    if So.dark (Sock.mk (Cape.cell ah aT) da) || So.dark (Sock.mk (Cape.cell bh bT) db) then
      joinDark (sureB ra rb) else
    let h := msgAnno ⟨So.hed (Sock.mk (Cape.cell ah aT) da), Pi.hed ra⟩ ⟨So.hed (Sock.mk (Cape.cell bh bT) db), Pi.hed rb⟩
    let t := msgAnno ⟨So.tel (Sock.mk (Cape.cell ah aT) da), Pi.tel ra⟩ ⟨So.tel (Sock.mk (Cape.cell bh bT) db), Pi.tel rb⟩
    ⟨joinKnit (sureB ra rb) h.sock t.sock, Pi.cons h.src t.src⟩
  | _, _ => Anno.dunno
termination_by Sock.msr a.sock + Sock.msr b.sock
decreasing_by
  · exact Nat.add_lt_add (msr_hed_lt (by simp) da) (msr_hed_lt (by simp) db)
  · exact Nat.add_lt_add (msr_tel_lt (by simp) da) (msr_tel_lt (by simp) db)

/-- The product an entry keeps after a run (`pm` in `+run`): the run's
product merged with the entry's, by `+msg-anno` if the product changed
already, else by `+double-int`. -/
def mergeProd (moved : Bool) (new old : Anno) : Anno :=
  if moved then msgAnno new old else doubleInt new old

/-! ## The entries of the graph and the memo -/

/-- `+$datum` without `callees` and `area`. -/
structure Datum where
  nomm : Nomm
  less : Sock
  indi : Cape
  seek : Cape
  prod : Sock
  map : Noun

/-- `*datum`: a function in progress not analysed yet, which needs nothing
and returns `%void`. -/
def Datum.bunt : Datum := ⟨Nomm.n0 0, Sock.dunno, Cape.no, Cape.no, Sock.void, A 0⟩

/-- What `fol-loop` reads of a callee's entry. -/
def Datum.tab (d : Datum) : TabEntry := ⟨d.less, d.indi, d.seek, d.prod, d.map⟩

/-- An entry: the identity `[more fol]` and its datum. -/
structure Entry where
  more : Sock
  fol : Noun
  d : Datum

/-- `+git-g`. -/
def gitG (g : Sock × Noun → Option Datum) (i : Sock × Noun) : Datum := (g i).getD Datum.bunt

/-- The test of `+git:mi` and of `+recursive-call` on an entry: the subject
sock `s` provides the code that the function used, and knows no more than
the function's own subject where it found no code for a direct call. -/
def hitTest (e : Entry) (s : Sock) : Option Bool :=
  (So.huge e.d.less s).bind fun h1 =>
  if h1 then So.huge (Ca.app e.d.indi s) (Ca.app e.d.indi e.more) else some false

/-- The datum with its product patched for the subject sock `s`. -/
def patchDatum (d : Datum) (s : Sock) : Datum :=
  let p := patchProd d.prod d.map s
  { d with prod := p.sock, map := p.src }

/-- The loop of `+recursive-call`: `true` is `%rec`, `false` is `%he`.  The
homeomorphic embedding `+he-sock` is a parameter: it only chooses between
two answers that are both sound. -/
def recLoop (he : Sock → Sock → Bool) (heOn : Bool) (g : Sock × Noun → Option Datum)
    (kid : Sock × Noun) : List (Sock × Noun) → Option (Option (Bool × (Sock × Noun)))
  | [] => some none
  | i :: stk =>
    if kid.2 ≠ i.2 then recLoop he heOn g kid stk else
    match hitTest ⟨i.1, i.2, gitG g i⟩ kid.1 with
    | none => none
    | some true => some (some (true, i))
    | some false =>
      if heOn = true ∧ he kid.1 i.1 = true then
        (msgSock kid.1 i.1).map fun m => some (false, (m, kid.2))
      else recLoop he heOn g kid stk

/-- `+recursive-call`. -/
def recursiveCall (he : Sock → Sock → Bool) (threshold : Nat) (kid : Sock × Noun)
    (stk : List (Sock × Noun)) (g : Sock × Noun → Option Datum) :
    Option (Option (Bool × (Sock × Noun))) :=
  recLoop he (decide (threshold ≤ (stk.filter (fun i => i.2 = kid.2)).length)) g kid stk

/-! ## Generalization by forgetting -/

/-- **`S` generalizes `T` by forgetting**: `S` is `T`, or a sock whose cape
is `|`, or the knit of generalizations of the head and the tail of `T`.
Its facts are in `Stat.lean`; it is defined here for `Answers.hitGen`. -/
inductive GenLe : Sock → Sock → Prop where
  | refl (T : Sock) : GenLe T T
  | no (T : Sock) (d : Noun) : GenLe T (Sock.mk Cape.no d)
  | knit {T S1 S2 : Sock} : GenLe (So.hed T) S1 → GenLe (So.tel T) S2 → GenLe T (So.knitFold S1 S2)

/-! ## What the table of a converged run is -/

/-- How the table of the last run of a function answers a call of the
formula `f` on the subject sock `s`, from the final graph `G`:

* `exact`: the entry of the identity `[s f]` (found in the graph, or made by
  `+analyze`);
* `hit`: an entry that passes the test of `+git:mi` and `+recursive-call`
  (`%rec`), with its product patched for `s`;
* `hitGen`: an entry that passes the test at a sock `s` that generalizes
  `s0`, with its product patched for `s0`.  This is the `%rec` branch after
  `%he` steps: `+recursive-call` tests the generalized sock, and the Hoon
  patches with the sock the loop began with (`sock.prod.s`);
* `gen`: the answer for an identity whose subject sock generalizes `s`
  (`%he`, with the subject `+msg-sock` makes);
* `fold`: the answer for the identity of `s` through `+fold-dark`.  A direct
  call at the site sock `s` looks up the identity `[(fold-dark s) fol]`
  (`id-there`), and an entry found there is used as it is.  For example a call
  whose subject sock is `[[| |] 0 0]` is answered by the entry of `[| 0]`. -/
inductive Answers (G : Entry → Prop) : Sock → Noun → TabEntry → Prop where
  | exact {e : Entry} : G e → Answers G e.more e.fol e.d.tab
  | hit {e : Entry} {s : Sock} : G e → hitTest e s = some true →
      Answers G s e.fol (patchDatum e.d s).tab
  | hitGen {e : Entry} {s s0 : Sock} : G e → hitTest e s = some true → GenLe s0 s →
      Answers G s0 e.fol (patchDatum e.d s0).tab
  | gen {s s' m : Sock} {f : Noun} {a : TabEntry} : msgSock s s' = some m → Answers G m f a →
      Answers G s f a
  | fold {s s' : Sock} {f : Noun} {a : TabEntry} : foldDark s = some s' → Answers G s' f a →
      Answers G s f a

/-- The code table has a nomm for the bell of every entry. -/
def CodeHas (code : Bell → Option Nomm) (G : Entry → Prop) : Prop :=
  ∀ e, G e → ∃ nb, code ⟨e.d.less, e.fol⟩ = some nb

theorem answers_code {G : Entry → Prop} {code : Bell → Option Nomm} (hc : CodeHas code G)
    {s : Sock} {f : Noun} {a : TabEntry} (h : Answers G s f a) : ∃ nb, code ⟨a.less, f⟩ = some nb := by
  induction h with
  | exact he => exact hc _ he
  | hit he _ => exact hc _ he
  | hitGen he _ _ => exact hc _ he
  | gen _ _ ih => exact ih
  | fold _ _ ih => exact ih

/-! ## What convergence must give for `CodeOK`

`CodeOK` asks of the nomm of every bell `[less fol]` that it satisfy `Annot`
on every subject of `less`.  An entry's nomm comes from the last run of
`fol-loop` on its identity `[more fol]`, which alone gives `Annot` on
the subjects of `more` only; `less` is `app:ca want more`, which knows less.
So `CodeOK` at convergence needs the
relative soundness of `fol-loop` (`folTopR_wantSound`, `FolRel.lean`): that the
analysis decides direct calls, inlining and memoization only on the parts of
the subject that `want` records, through the provenance of `+pi`.  `annot_of_graphM` (`MemoPoke.lean`) has the
conclusion for the entries of a graph. -/

end SkaModel
end Formalization
