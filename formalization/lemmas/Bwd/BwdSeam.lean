import lemmas.Bwd.BwdProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (LIB): the seam of the converse (track BWD, run three, 2026-12-22)

Since stage three of the port the laws stand at the library of the section (`LibAt`, `libT`,
`lemmas/Run/Model/Ska/CompDirect.lean`): a declaration that names the library takes `{libS : Lib} [LibAt libS]`,
and its statement shows `libT`.  Here the two statements of the converse that the top takes are read with the
library VISIBLE: at a library `lib`, `FinBwd` and `FinMonoBwd` are statements about `execEntry lib` and
`nommF lib`, by `Iff.rfl`.  The top instantiates them at the pill's library under `haveI : LibAt lib := ⟨⟩`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(BWD) at one straight by arguments, at the library `lib`**: a statement about `execEntry lib` and
`nommF lib`. -/
theorem finBwd_at (lib : Lib) [LibAt lib] (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (str : Straight TM) :
    FinBwd (libS := lib) need code b nm str ↔
    ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
      OracleBwd (libS := lib) O code need → TraceBlind O → Fits (libS := lib) code nm subj →
      SkaModel.Fits b.less subj → split str.need subj = some vals →
      (execEntry lib O st str vals trace (A 0)).isSome = true →
      ∃ fuel, (nommF lib (A 0) code fuel trace subj nm).isSome = true :=
  Iff.rfl

/-- **(BWD) at `mono` `&`, at the library `lib`.** -/
theorem finMonoBwd_at (lib : Lib) [LibAt lib] (need : Bell → Option NeedOrd) (code : Bell → Option Nomm)
    (nm : Nomm) (str : Straight TM) :
    FinMonoBwd (libS := lib) need code nm str ↔
    ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun),
      OracleBwd (libS := lib) O code need → TraceBlind O → Fits (libS := lib) code nm subj →
      (execEntry lib O st str [subj] trace (A 0)).isSome = true →
      ∃ fuel, (nommF lib (A 0) code fuel trace subj nm).isSome = true :=
  Iff.rfl

/-- **The backward oracle at the library `lib`**, its clause of a call by arguments: the reference is
`nommF lib`. -/
theorem OracleBwd.args_at (lib : Lib) [LibAt lib] {σ : Type} {O : Oracle σ} {code : Bell → Option Nomm}
    {need : Bell → Option NeedOrd} (h : OracleBwd (libS := lib) O code need) :
    ∀ st b nm x vals t a, code b = some nm → SkaModel.Fits b.less x →
      (need b).bind (fun nd => split nd x) = some vals → O.call st b false vals t (A 0) = some a →
      ∃ m r, nommF lib (A 0) code m t x nm = some r ∧ sameAnswer (some a) (some (r, st)) :=
  h.args

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.finBwd_at
#print axioms Formalization.SkaModel.RunSpec.finMonoBwd_at
