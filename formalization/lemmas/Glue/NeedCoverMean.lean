import lemmas.Glue.NeedCoverDrop
import lemmas.Ska.NommSem

/-! # `NeedCoverImp` is false in general: a `%mean` trace and a folded test (track SR5, README Gaps 38)

`NeedCoverImp` (track SR4, `Glue/NeedCoverDrop.lean`) asks `NeedCover` at the may need of the run of
`+run-shape` with every callee impure: `+mink` gives one result, fuel for fuel and trace for trace, on
two subjects of the sock that differ only where that need reads nothing.  Two witnesses show that
this is false even where the nomm is a faithful annotation of the formula (`Annot`, with a table that
satisfies `CodeOK` and whose need is the callee's own) and no call is dropped:

* **`not_needCoverImp_mean`**: a `%mean` hint, `[11 [%mean clue] [0 0]]`.  `+run-shape` gives the clue
  the need of the trap's arm (`callee-need b`, line 4604 of `+run-shape`), not the whole trap; `+mink`
  pushes the WHOLE trap onto the trace, so where the body crashes the two traces hold two traps that
  differ where the arm reads nothing.  Here the arm `[1 0]` reads nothing, the may need is `%none`,
  and the subjects `0` and `1` give the traces `[%mean [[1 0] 0]]` and `[%mean [[1 0] 1]]`.
  (The compiled code pushes the deferred arm call instead, `[%hmp a v]` of line 3054: its frame agrees
  with +mink's only up to the arm's product, by design.)
* **`not_needCoverImp_fold`**: a test that `+know` may fold (`Annot.fold`: the formula returns `0` on
  every subject), `?:(=(0 .) 0 0)` with a deeper `no` branch.  The nomm is the literal `[1 0]`, whose
  need is `%none`, while `+mink` still runs the test and a branch whose depth depends on the subject:
  at fuel `3` it ends on `0` and runs out on `1`.  The same holds wherever `Annot` drops a
  computation (`fold`, `six0`, `six1`, `inline`, `memo`, `n8l`): its depth is not in the nomm.

So the induction over `runShape` (track SR3 7.2) needs two facts that the run does not give: the clue
of every `%mean` read whole (or traces compared up to the traps), and every computation the
annotation drops of one depth on the sock.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Compiler

/-! ## 1. A `%mean` clue whose arm reads nothing -/

/-- The trap's arm, `[1 0]`: it reads nothing of its subject. -/
def meanArm : Noun := C (A 1) (A 0)

/-- The clue `[[1 meanArm] [0 1]]`: the trap `[meanArm subject]` (as `~_  |.(0)` builds it). -/
def meanClue : Noun := C (C (A 1) meanArm) (C (A 0) (A 1))

/-- The bell of the trap's arm (its subject known nowhere). -/
def meanBell : Bell := ⟨sockNo, meanArm⟩

/-- The formula `[11 [%mean meanClue] [0 0]]`: the body crashes. -/
def meanF : Noun := C (A 11) (C (C (A Tag.mean) meanClue) (C (A 0) (A 0)))

/-- Its nomm, as `fol-loop` gives it: the trap's arm a direct call of `meanBell`. -/
def meanNomm : Nomm :=
  Nomm.mean (Nomm.cons (Nomm.n1 meanArm) (Nomm.n0 1)) meanBell (Nomm.n0 0) (C (A 0) (A 0)) Option.none

/-- The table: the arm's nomm, the literal `0`. -/
def meanCode : Bell → Option Nomm := fun b => if b = meanBell then some (Nomm.n1 (A 0)) else Option.none

/-- The environment: the arm's need is `%none` (its own may need, `meanArmMay`), the arm impure. -/
def meanEnv : ShapeEnv where
  need _ := some NeedOrd.none
  sure _ := NeedOrd.none
  jet _ := false
  pure _ := some false
  cod b := meanCode b

/-- **The nomm is faithful**: `Annot` on every subject. -/
theorem meanAnnot (lib : Lib) : Annot lib meanCode (fun _ => True) meanF meanNomm :=
  Annot.mean (Annot.cons Annot.n1 Annot.n0) Annot.n0 ⟨_, rfl⟩

/-- **The table is faithful** (`CodeOK`). -/
theorem meanCodeOK (lib : Lib) : CodeOK lib meanCode := by
  intro bl nb h
  unfold meanCode at h
  by_cases e : bl = meanBell
  · subst e
    simp only [if_true, Option.some.injEq] at h
    subst h
    exact Annot.n1
  · simp [e] at h

/-- **The arm's need is its own may need**: the run on the arm's nomm reads nothing. -/
theorem meanArmMay :
    mayOfRun (S := DropSet) (impureEnv meanEnv) Option.none (Nomm.n1 (A 0)) ⟨0, HoonSet.empty⟩ Cape.no
      = some NeedOrd.none := rfl

/-- **The may need of the impure run is `%none`.** -/
theorem meanMay :
    mayOfRun (S := DropSet) (impureEnv meanEnv) Option.none meanNomm ⟨0, HoonSet.empty⟩ Cape.no
      = some NeedOrd.none := rfl

/-- **`+mink` crashes with the whole trap on the trace.** -/
theorem meanRun (lib : Lib) (gul : Noun) (x : Noun) :
    minkF lib gul 3 [] x meanF = some (Tone.two [(Tag.mean, C meanArm x)]) := by
  cases x <;> rfl

/-- **`NeedCoverImp` IS FALSE AT A `%mean`** whose clue's need is not whole: the nomm and the table are
faithful (`meanAnnot`, `meanCodeOK`), the impure run's may need is `%none` (`meanMay`), and at fuel `3`
the subjects `0` and `1` crash with two traces (`meanRun`). -/
theorem not_needCoverImp_mean (lib : Lib) :
    ¬ NeedCoverImp (S := DropSet) lib sockNo meanF meanEnv Option.none meanNomm ⟨0, HoonSet.empty⟩ := by
  intro h
  have e := h NeedOrd.none meanMay (A 0) (A 1) trivial trivial trivial (A 0) 3 []
  rw [meanRun, meanRun] at e
  simp only [Option.some.injEq, Tone.two.injEq, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at e
  cases e

/-! ## 2. A folded test -/

/-- `?:(=(0 .) 0 0)` with the `no` branch two levels deeper:
`[6 [5 [0 1] [1 0]] [1 0] [7 [0 1] [7 [0 1] [1 0]]]]`.  It returns `0` on every subject. -/
def foldF : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 0))))
    (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 1) (A 0))))))))

/-- It returns `0` on every subject, at fuel `4`. -/
theorem foldRun (lib : Lib) (gul : Noun) (tm : Trace) (x : Noun) :
    minkF lib gul 4 tm x foldF = some (Tone.zero (A 0)) := by
  rcases x with a | ⟨p, q⟩
  · by_cases h : a = 0
    · subst h; rfl
    · have e : eqCode (A a) (A 0) = A 1 := by simp [eqCode, h]
      simp only [minkF, minkStep, foldF, tbind, slot?, axisPath, axisPathFuel, slotAtPath, e]
  · rfl

/-- **The literal `[1 0]` is a faithful nomm of `foldF`** (`Annot.fold`), with any table. -/
theorem foldAnnot (lib : Lib) (code : Bell → Option Nomm) :
    Annot lib code (fun _ => True) foldF (Nomm.n1 (A 0)) :=
  Annot.fold fun x gul _ => ⟨4, foldRun lib gul [] x⟩

/-- **The may need of the literal is `%none`**, in any environment. -/
theorem foldMay (env : ShapeEnv) :
    mayOfRun (S := DropSet) (impureEnv env) Option.none (Nomm.n1 (A 0)) ⟨0, HoonSet.empty⟩ Cape.no
      = some NeedOrd.none := rfl

/-- **`NeedCoverImp` IS FALSE WHERE THE ANNOTATION FOLDS** a computation of varying depth: at fuel `3`
`+mink` ends on the subject `0` and runs out on `1`. -/
theorem not_needCoverImp_fold (lib : Lib) (env : ShapeEnv) :
    ¬ NeedCoverImp (S := DropSet) lib sockNo foldF env Option.none (Nomm.n1 (A 0)) ⟨0, HoonSet.empty⟩ := by
  intro h
  have e := h NeedOrd.none (foldMay env) (A 0) (A 1) trivial trivial trivial (A 0) 3 []
  have e0 : minkF lib (A 0) 3 [] (A 0) foldF = some (Tone.zero (A 0)) := rfl
  have e1 : minkF lib (A 0) 3 [] (A 1) foldF = Option.none := rfl
  rw [e0, e1] at e
  cases e

#check @meanAnnot
#check @meanCodeOK
#check @meanArmMay
#check @meanMay
#check @meanRun
#check @not_needCoverImp_mean
#check @foldRun
#check @foldAnnot
#check @foldMay
#check @not_needCoverImp_fold
#print axioms not_needCoverImp_mean
#print axioms not_needCoverImp_fold
#print axioms meanCodeOK

end Glue
end SkaModel
end Formalization
