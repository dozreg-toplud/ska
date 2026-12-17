import lemmas.Ska.PokeBake
import lemmas.Ska.WellFormedFacts
import lemmas.Ska.SockNorm

/-!
# The root bell of a `%full` poke does not have the sock `%void` (track TOT, clause A4)

`+ska-poke` (Hoon 1822, 1842) makes the root bell `[less-code.root-datum fol]`, and the member compile asserts
`?>  ?=(^ less.b)` (Hoon 3504) of every bell it is given.  The author's statement (2026-12-17): the root sock of
a `%full s f` poke is the known `[& s]`.  What was owed: the code requirement of the root is then not `%void`.

It follows from the theorems of the scan and the bake that build at this head (`skaPokeB_sound`,
`lemmas/Ska/PokeBake.lean`): the poke keeps `InvB`, whose clause `bellNV` says that no bell of the code table has
the sock `%void`, and the root bell it returns has an entry in the table.

* `rootBell_not_void`: for any root sock that is well formed, normal, tidy and not `%void`;
* `rootBell_not_void_full`: for the root sock `[& s]` of a `%full s f` poke, with no premise on the sock;
* `codeBell_not_void`: after the poke, of every bell of the code table (the callees that `+compile-scc-in` is
  given through `+callee-compiled` are bells of this table).

Executed on the Hoon (instrumented copy, `total/hoonx`): 36,416 of 36,416 `%full` pokes, among them 321 pokes
whose root formula crashes at once or whose subject is an atom, and 8,746 of 8,746 member compiles.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- The root bell that `+ska-poke` returns does not have the sock `%void`. -/
theorem rootBell_not_void {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hinv : InvB lib L) (hw : WellFormed root.1) (hnr : NormSock root.1) (hnvr : root.1 ≠ Sock.void)
    (htd : Tidy root.1) (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg')) :
    rb.less ≠ Sock.void := by
  obtain ⟨hi, nb, hnb⟩ := skaPokeB_sound env hinv hw hnr hnvr htd h
  exact hi.bellNV rb nb hnb

/-- After the poke no bell of the code table has the sock `%void`. -/
theorem codeBell_not_void {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hinv : InvB lib L) (hw : WellFormed root.1) (hnr : NormSock root.1) (hnvr : root.1 ≠ Sock.void)
    (htd : Tidy root.1) (h : skaPokeB env jet fold frozen n bf root L reg = some (rb, L', reg'))
    {bl : Bell} {nb : Nomm} (hb : realOf L'.code bl = some nb) : bl.less ≠ Sock.void :=
  (skaPokeB_sound env hinv hw hnr hnvr htd h).1.bellNV bl nb hb

/-- **A4**: the root bell of a `%full s f` poke (root sock `[& s]`) does not have the sock `%void`. -/
theorem rootBell_not_void_full {lib : Lib} (env : Env R) {jet : (Bell → Option Datum) → R → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {s f : Noun} {L L' : LongB M} {reg reg' : R} {rb : Bell}
    (hinv : InvB lib L)
    (h : skaPokeB env jet fold frozen n bf (Sock.mk Cape.yes s, f) L reg = some (rb, L', reg')) :
    rb.less ≠ Sock.void :=
  rootBell_not_void env hinv (wf_yes s) (normSock_yes s) (by intro hv; cases hv) (tidy_yes s) h

end Formalization.SkaModel.Total
