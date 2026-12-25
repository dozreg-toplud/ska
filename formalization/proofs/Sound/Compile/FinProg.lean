import proofs.Sound.Compile.FinProgDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (PROG): the premises that are not laws of a code

(PROG) says of a table of nomms `code` and a CLOSED table of compiled code `P` (every call op by subject of a code of
`P` finds a code by subject in `P`), in which every straight satisfies (FIN) by fuel, that the oracle which RUNS the
compiled callees answers as the reference does.  The measure is the fuel of the reference: the code by subject of a
bell asks only calls that the reference runs with less fuel, and the code by arguments asks such calls and, at its
fall, the bell itself by subject at the fuel of the run.

The premises of (PROG) that are not laws of a code are here:

* `FolOK`: (FOL) of the table;
* `NeedDet`: (NEED-DET), a statement about the reference and the need alone;
* `TraceBlind`: the answer does not see the content of mean frames. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The clause `trace`: a code does not read the content of mean frames -/

/-- The oracle does not read the content of mean frames (the same statement as `OracleTrace`
of `proofs/Sound/Run/RunSoftEmit.lean`). -/
def TraceBlind (O : Oracle σ) : Prop :=
  ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-! ## 3. A code depends on its oracle through its calls -/

section Congr

variable {O O' : Oracle σ} {S : Bell → Prop}

end Congr

/-! ## 4. The premises of the table -/

/-- **(FOL) for the table**: on every subject that fits a bell, the formula parts that the code of the bell's nomm
does not run return (`FolAt`, `proofs/Sound/Run/LawRun.lean`).  `FolAt` of a caller does not descend into the nomm of
a callee, so (FOL) of the callees is asked of the table. -/
def FolOK (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ b nm x, code b = some nm → SkaModel.Fits b.less x → FolAt (gul := gul) code nm x

/-- **(NEED-DET): the reference does not see what `+soft-cons` changes.**  On a subject `x` that fits the bell and
the subject `y` that `+soft-cons` rebuilds of it for the need of the bell (`Reb`: some leaves that the need does
not have hold the data of the bell's sock), the reference gives, at the same fuel, outcomes that are the same up
to the content of mean frames.  A statement about `nommF` and the need alone, on the pairs that the clause `soft`
of `OracleAt` asks: the code by subject
is run on `y` where the reference ran on `x`. -/
def NeedDet (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ b nm nd x y t m r, code b = some nm → need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommF libT gul code m t x nm = some r →
    ∃ r', nommF libT gul code m t y nm = some r' ∧ blur (some r') = blur (some r)

/-- What (RUN) takes of a subject that fits its bell: `CodeOK` and (FOL) of the table. -/
theorem fits_of_table {code : Bell → Option Nomm} (hc : CodeOK libT code) (hfol : FolOK (gul := gul) code) {b : Bell}
    {nm : Nomm} {x : Noun} (hb : code b = some nm) (hx : SkaModel.Fits b.less x) : Fits (gul := gul) code nm x :=
  ⟨⟨_, _, hc b nm hb, hx⟩, hfol b nm x hb hx⟩

/-! ## 5. The oracle on the bells that have code, and the reference on the others -/

theorem sameAnswer_map {a b : Option Tone} (st : σ) (h : blur a = blur b) :
    sameAnswer (a.map fun r => (r, st)) (b.map fun r => (r, st)) := by
  have hs := blur_isSome h
  cases a with
  | none =>
    cases b with
    | none => exact ⟨rfl, rfl⟩
    | some y => cases hs
  | some x =>
    cases b with
    | none => cases hs
    | some y => exact ⟨h, rfl⟩

/-! ## 6. The knot -/

section Knot

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

end Knot

end Formalization.SkaModel.RunSpec
