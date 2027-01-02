import proofs.Sound.Analysis.FolLoopSound
import proofs.Sound.Analysis.Patch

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

/-- The test of an entry under the mask `m`: the subject sock `s` provides the
code that the function used, and knows no more than the function's own
subject under `m`. -/
def testUnder (m : Cape) (e : Entry) (s : Sock) : Option Bool :=
  (So.huge e.d.less s).bind fun h1 =>
  if h1 then So.huge (Ca.app m s) (Ca.app m e.more) else some false

/-- The test of `+recursive-call` on a function in progress: the mask is
`indi`, where the function found no code for a direct call. -/
def hitTest (e : Entry) (s : Sock) : Option Bool := testUnder e.d.indi e s

/-- The test of `+git:mi` on a finished function: the mask is `seek`, where
the function sought a formula for an indirect call, found or not. -/
def memoTest (e : Entry) (s : Sock) : Option Bool := testUnder e.d.seek e s

/-- What the soundness of an answer needs of either test: the subject sock
provides the code that the function used.  The second half of the tests only
decides how good the answer is. -/
def Hits (e : Entry) (s : Sock) : Prop := So.huge e.d.less s = some true

theorem testUnder_hits {m : Cape} {e : Entry} {s : Sock} (h : testUnder m e s = some true) : Hits e s := by
  simp only [testUnder, Option.bind_eq_some_iff] at h
  obtain ⟨h1, hh, h⟩ := h
  cases h1 with
  | false => simp at h
  | true => exact hh

/-- The datum with its product patched for the subject sock `s`. -/
def patchDatum (d : Datum) (s : Sock) : Datum :=
  let p := patchProd d.prod d.map s
  { d with prod := p.sock, map := p.src }

/-- `+mask-mug`: the part of a subject under the cape `c`, as a hash.  The hash `+mug` is a parameter: it only
spares tests. -/
def maskMug (mug : Noun → Nat) (c : Cape) (s : Sock) : Nat := mug (Ca.app c s).toNoun

/-- `+he-sig-in`: a bit for each leaf of the cape, by the `+mug` of the data under it. -/
def heSigIn (mug : Noun → Nat) : Cape → Noun → Nat
  | Cape.yes, d => 2 ^ (mug d % 4096)
  | Cape.no, _ => 1
  | Cape.cell _ _, Noun.atom _ => 1
  | Cape.cell a b, Noun.cell x y => heSigIn mug a x ||| heSigIn mug b y

/-- `+he-sig`. -/
def heSig (mug : Noun → Nat) : Sock → Nat
  | Sock.void => 0
  | Sock.mk c d => heSigIn mug c d

/-- The test of an embedding in `+recursive-call`: the bits of `smol` are among the bits of `big`, then
`+he-sock`. -/
def heTest (mug : Noun → Nat) (he : Sock → Sock → Bool) (big smol : Sock) : Bool :=
  decide (heSig mug smol = heSig mug smol &&& heSig mug big) && he big smol

/-- The first loop of `+recursive-call`: the first of the functions `kin` in progress with the formula of `kid`
whose subject has the same hash `kmug` under `cap` and that passes the test under `indi`. -/
def recKin (mug : Noun → Nat) (g : Sock × Noun → Option Datum) (cap : Cape) (kid : Sock × Noun) (kmug : Nat) :
    List (Sock × Noun) → Option (Option (Sock × Noun))
  | [] => some none
  | i :: kin =>
    if kmug ≠ maskMug mug cap i.1 then recKin mug g cap kid kmug kin else
    match hitTest ⟨i.1, i.2, gitG g i⟩ kid.1 with
    | none => none
    | some true => some (some i)
    | some false => recKin mug g cap kid kmug kin

/-- The loop of `+walk-kith`: up the chain of finders, at most `left` steps, to the first but `kid` itself that the
subject of `kid` embeds.  `kith` gives the next finder (`up`) and the number of them (`n`).  The bound `left` is a part
of its own: nothing else reads it. -/
def heUp (test : Sock → Sock → Bool) (kith : Sock × Noun → Option (Option (Sock × Noun) × Nat))
    (kid : Sock × Noun) : Nat → Option (Sock × Noun) → Option (Sock × Noun)
  | _, none => none
  | 0, some _ => none
  | left + 1, some u =>
    if u ≠ kid ∧ test kid.1 u.1 = true then some u else
    match kith u with
    | none => none
    | some k => heUp test kith kid left k.1

/-- `+walk-kith`: the nearest finder of the call that `kid` embeds, looked for where the chain from `top` has at least
`threshold` functions. -/
def walkKith (test : Sock → Sock → Bool) (threshold : Nat) (kid : Sock × Noun) (top : Option (Sock × Noun))
    (kith : Sock × Noun → Option (Option (Sock × Noun) × Nat)) : Option (Sock × Noun) :=
  match top.bind kith with
  | none => none
  | some k => if threshold ≤ k.2 + 1 then heUp test kith kid (k.2 + 1) top else none

/-- `he-stack`: with this many functions of one formula in progress, the embedding is checked against all of them. -/
def heStack : Nat := 1024

/-- The function that the call `kid` is generalized with: a finder (`+walk-kith`), else, with `heStack` functions of
the formula in progress (`kin`), the first of them that `kid` embeds. -/
def hePartner (test : Sock → Sock → Bool) (threshold : Nat) (kid : Sock × Noun) (kin : List (Sock × Noun))
    (top : Option (Sock × Noun)) (kith : Sock × Noun → Option (Option (Sock × Noun) × Nat)) : Option (Sock × Noun) :=
  match walkKith test threshold kid top kith with
  | some u => some u
  | none => if heStack ≤ kin.length then kin.find? (fun i => test kid.1 i.1) else none

/-- `+recursive-call`: `true` is `%rec`, `false` is `%he`.  The homeomorphic embedding `+he-sock` is a parameter: it
only chooses between two answers that are both sound. -/
def recursiveCall (mug : Noun → Nat) (he : Sock → Sock → Bool) (threshold : Nat) (kid : Sock × Noun)
    (kin : List (Sock × Noun)) (g : Sock × Noun → Option Datum) (cap : Cape) (top : Option (Sock × Noun))
    (kith : Sock × Noun → Option (Option (Sock × Noun) × Nat)) : Option (Option (Bool × (Sock × Noun))) :=
  (recKin mug g cap kid (maskMug mug cap kid.1) kin).bind fun r =>
  match r with
  | some i => some (some (true, i))
  | none =>
    match hePartner (heTest mug he) threshold kid kin top kith with
    | none => some none
    | some u => (msgSock kid.1 u.1).map fun m => some (false, (m, kid.2))

/-! ## What the table of a converged run is -/

/-- How the table of the last run of a function answers a call of the
formula `f` on the subject sock `s`, from the final graph `G`:

* `exact`: the entry of the identity `[s f]` (found in the graph, or made by
  `+analyze`);
* `hit`: an entry that passes the test of `+git:mi` or of `+recursive-call`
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
  | hit {e : Entry} {s : Sock} : G e → Hits e s →
      Answers G s e.fol (patchDatum e.d s).tab
  | hitGen {e : Entry} {s s0 : Sock} : G e → Hits e s → GenLe s0 s →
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
