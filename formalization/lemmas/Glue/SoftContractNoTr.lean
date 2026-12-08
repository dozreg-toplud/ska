import lemmas.Glue.SoftContractOpt

/-!
# The bracket leaf of the hint-free soft contracts as ONE named premise (track S3, 2026-12-09)

`SoftOptLeaves` (`Glue/SoftContractOpt.lean`, track S2) asks the bracket of the trace hints
(`∃ K, TrimBr`) at every soft straight.  At a hint-free nomm (the scopes of `softContract` and
`softPess`) the bracket is `trimBr_of_noTr` of `NoTr` (no block has a trace-hint op), so the leaf
`br` of those two fields is ONE statement about the model of code emission, **`SoftNoTr`**: the soft
finish `finishLFCS2` of a hint-free nomm emits no trace-hint op.

* **`SoftNoTr`** (kind M, a fact of the model of code emission; OPEN; EXECUTED on the registered corpus by
  `tools/hoon/softrun.py --notr`: no hint-free bell has a trace-hint op in its raw n-ary or whole-subject
  straight, see `reports-2026-12-09/track-S3.md`).  Why it is open: the run calculus `kurs_run`
  (`Ska/RawInvCLKURunCases.lean`) proves an invariant over EVERY nomm, and its emitter field
  `KUStepsG.hop` quantifies over every blob, so no instance keeps `NoTr` (the hint cases emit
  `%hdp`/`%hde`/`%hmp`/`%hme`/`%hcp`/`%hce`); and `softEmit` emits `%hdp`/`%hde %mean` at a soft call of
  kind `2`, which only `%mean` makes.  A proof needs `kurs_run` at a nomm class closed under sub-nomms
  (here `noHint`) whose hint cases are discharged by the class, plus the finish's steps (`coerceLazyLS`,
  `softDone softEmit` with no kind-`2` entry, the bake's `%imm`s, `finPes`: `+coerce-soft` and
  `+to-straight`, which renames ops and keeps `trOp`).
* **`softBr_of_noTr`**: `SoftNoTr` gives the bracket at every hint-free soft straight of `softR`.
* **`softOptLeaves_of_noTr`**: at a hint-free soft straight, `SoftOptLeaves` from the three other leaves
  (`raw`, `facts`, `entry`) and `SoftNoTr`; with `softContract_of_leaves` / `softPess_of_leaves` the two
  hint-free fields ask `raw`, `facts`, `entry` at their scopes and `SoftNoTr` once.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

open Comp in
/-- **SOFTNOTR** (M; OPEN; EXECUTED, `softrun.py --notr`): the soft finish of a hint-free nomm has no
trace-hint op in any block (at the soft reference's set and map, every environment, order, cape, bake and
pessimization). -/
def SoftNoTr : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tapS : TreapMap mugF SoftCall → List (Nat × SoftCall))
    (nm : Nomm) (ord : NeedOrd) (less : Cape) (bake : Need → Need × List (Nat × Noun))
    (pes : Option (Bell × NeedOrd)) (s : Straight (TreapMap mugF)),
    nm.noHint = true → finishLFCS2 (S := CSet) env snd tapS nm ord less bake pes = some s → Raw.NoTr s.blocks

/-- **The bracket at a hint-free soft straight** from `SoftNoTr` (`trimBr_of_noTr`). -/
theorem softBr_of_noTr (hN : SoftNoTr) {long : LongB FinMap} {jets hot : Noun} {b : Bell} {nm : Nomm}
    {s : Straight (TreapMap mugF)} (hs : softR (DOf tabOf) long jets hot b false = some s)
    (hinl : inlP long jets hot b = some nm) (hh : nm.noHint = true) : ∃ K, Opt.TrimBr s.blocks K := by
  obtain ⟨cape, data, nm', -, hinl', hfin⟩ := softR_finish hs
  rw [hinl] at hinl'
  cases hinl'
  exact ⟨_, Raw.trimBr_of_noTr (hN _ _ _ _ _ _ _ _ _ hh hfin)⟩

/-- **The leaves of a hint-free soft form** from `raw`, `facts`, `entry` and `SoftNoTr`. -/
theorem softOptLeaves_of_noTr (hN : SoftNoTr) {long : LongB FinMap} {jets hot : Noun} {b : Bell} {nm : Nomm}
    {s : Straight (TreapMap mugF)} (hs : softR (DOf tabOf) long jets hot b false = some s)
    (hinl : inlP long jets hot b = some nm) (hh : nm.noHint = true)
    (hraw : BellContract libP (refN ArP (refS (DOf tabOf)) long jets hot) b false s)
    (hF : RefOptFacts long jets hot b s) (hE : SoftEntry b s) : SoftOptLeaves long jets hot b s :=
  ⟨hraw, hF, softBr_of_noTr hN hs hinl hh, hE⟩

#check @SoftNoTr
#check @softBr_of_noTr
#check @softOptLeaves_of_noTr
#print axioms softBr_of_noTr
#print axioms softOptLeaves_of_noTr

end Glue
end SkaModel
end Formalization
