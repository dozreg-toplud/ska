import proofs.Sound.Interpreter.Contract
import proofs.Model.Ska.NommSem

/-!
# `nomm`: its type, a semantics, and the invariant the analysis must give it

The start of stage 3.  `Nomm` is `+$nomm` of `nock-compilation.hoon`, with
its noun layout.  `nommF` runs a nomm as the compiled code means it: as
`+mink` would run the formula, except that a direct call (`%2` with a bell)
runs the callee's nomm from a code table on the subject, and the formula that
`q` computes is evaluated and dropped.

`Annot code P f n` is the invariant: the nomm `n` is a faithful annotation of
the formula `f` for every subject in `P` (what the analysis knows of the
subject, read as a set of nouns), given the nomms of the callees in `code`.
It follows the cases of `fol-loop` in `+run:ska-callgraph`, and states as side
conditions what the analysis must ensure:

* at a direct call, every subject in `P` gives a product of `p` that fits the
  callee's sock and a formula from `q` that is the callee's formula;
* at an inlined call, the formula-formula `q`, which the nomm drops, returns
  the inlined formula on every subject in `P`, from any scry gate: it neither
  crashes, nor loops, nor blocks (the fixed `+fol-loop` inlines only when
  `+safe-fol-fol` holds of its nomm, which should imply this);
* the default case, a crash, only for formulas on which `+mink` crashes with
  the trace as it is (the fixed `+fol-loop` analyses an atom operand as
  `[%0 0]` in its place, which is this case for the atom).

The table of callees is a separate invariant, `CodeOK`: an inductive `Annot`
cannot hold the callee's annotation, which for a recursive function would hold
the caller's again.

`%bare` is an indirect call of the hinted formula itself, which the fixed
`+eval-top` gives to `+mink`; `%memo` is the memoized call `[2 [0 1] 1 f]`
with the clue dropped.

`NommAgree.lean` proves that `Annot` and `CodeOK` make `nommF` agree with
`minkF`.
-/

namespace Formalization
namespace SkaModel

open Nock


def Nomm.toNoun : Nomm → Noun
  | cons p q => C p.toNoun q.toNoun
  | n0 p => C (A 0) (A p)
  | n1 p => C (A 1) p
  | n2 p q info =>
      C (A 2) (C p.toNoun (C q.toNoun (unitNoun (fun i => C i.1.toNoun (C (unitNoun id i.2.1) (C i.2.2.sock.toNoun (unitNoun EvVal.toNoun i.2.2.val)))) info)))
  | n3 p => C (A 3) p.toNoun
  | n4 p => C (A 4) p.toNoun
  | n5 p q => C (A 5) (C p.toNoun q.toNoun)
  | n6 p q r => C (A 6) (C p.toNoun (C q.toNoun r.toNoun))
  | n7 p q => C (A 7) (C p.toNoun q.toNoun)
  | n10 a v q => C (A 10) (C (C (A a) v.toNoun) q.toNoun)
  | n11s tag q body => C (A 11) (C (A tag) (C q.toNoun body))
  | n11d tag h q body => C (A 11) (C (C (A tag) h.toNoun) (C q.toNoun body))
  | n12 p q => C (A 12) (C p.toNoun q.toNoun)
  | mean p b q body k =>
      C (A Tag.mean) (C p.toNoun (C b.toNoun (C q.toNoun (C body (unitNoun id k)))))







/-- A site that says nothing, as the scan leaves it. -/
theorem siteFits_dunno (lib : Lib) (g y : Noun) : SiteFits lib g ⟨Sock.dunno, none⟩ y :=
  ⟨⟨trivial, trivial⟩, fun _ h => by cases h⟩

/-- Every nomm of the table stands for its bell's formula on the bell's sock. -/
def CodeOK (lib : Lib) (code : Bell → Option Nomm) : Prop :=
  ∀ bl nb, code bl = some nb → Annot lib code (Fits bl.less) bl.fol nb

/-- **The bell of a direct call has a nomm**: a nomm `[%2 p q `[bl k a]]` that
satisfies `Annot` calls a bell of the table. -/
theorem Annot.n2_code {lib : Lib} {code : Bell → Option Nomm} :
    ∀ {P f n}, Annot lib code P f n → ∀ {p q : Nomm} {bl : Bell} {k : Option Noun} {a : SiteK},
      n = Nomm.n2 p q (some (bl, k, a)) → ∃ nb, code bl = some nb := by
  intro P f n h
  induction h with
  | direct _ _ hc _ _ _ _ => intro p q bl k a e; cases e; exact ⟨_, hc⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro p q bl k a e; cases e

end SkaModel
end Formalization
