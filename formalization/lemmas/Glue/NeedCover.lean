import lemmas.Glue.SoftReads
import lemmas.Ska.RunShape

/-! # `NeedCover` against `+run-shape` (track SR3)

`NeedCover lib k np f` (`Glue/SoftReads.lean`, kind C) asks that `+mink` on `f` give one result,
FUEL FOR FUEL, on two subjects of the sock `k` that differ only where `np` reads nothing; F2's link to
the compiler (`rebuildMink_of_kept`) asks it at the plain need `bakeNeedOrd n b.less`.

## 1. It is false where `+run-shape` drops a pure call

`+run-shape` (line 4474, model `Comp.runShape`, case `%2` with `info`) DROPS the subject need of a
call whose product is not used when the callee is `pure` ("no crashes + no hints", `eval-finalized`):
`$(nomm p.nomm, goal [%next none])`.  `+mink` still runs the dropped call, and the depth of that run
(the fuel of `minkF`, one level per recursion) depends on the subject the need no longer reads.  So two
subjects that differ only where the need reads nothing can run out of fuel at different levels:
**`not_needCover_drop`** (a witness: the callee `dropC`, `?:(=(0 .) 0 +(+(+(0))))` on its whole
subject, is pure and total, `dropC_total`; the caller `dropF` is `=>((dropC .) 0)`; `+run-shape` gives
the empty laze on it, `dropShape`, whose collapse and `+laze-may` are `%none`, `dropNeed`; and at fuel
`5` `+mink` gives `0` on the subject `0` and runs out on `1`).  The need is sound for the RESULT of
`+mink` (both runs end, with `0`); only the fuel differs.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp

/-! ## 1. The witness -/

/-- The callee, `?:(=(0 .) 0 +(+(+(0))))`: `[6 [5 [0 1] [1 0]] [1 0] [4 [4 [4 [1 0]]]]]`; pure (no
crash, no hint) and total, with a depth that depends on its subject. -/
def dropC : Noun :=
  C (A 6) (C (C (A 5) (C (C (A 0) (A 1)) (C (A 1) (A 0))))
    (C (C (A 1) (A 0)) (C (A 4) (C (A 4) (C (A 4) (C (A 1) (A 0)))))))

/-- The caller: `[7 [2 [0 1] [1 dropC]] [1 0]]`, the call's product unused. -/
def dropF : Noun := C (A 7) (C (C (A 2) (C (C (A 0) (A 1)) (C (A 1) dropC))) (C (A 1) (A 0)))

/-- The sock that knows nothing. -/
def sockNo : Sock := Sock.mk Cape.no (A 0)

/-- The callee's bell. -/
def dropBell : Bell := ⟨sockNo, dropC⟩

/-- The caller's nomm (the call known: `info = [dropBell ~]`). -/
def dropNomm : Nomm :=
  Nomm.n7 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 dropC) (some (dropBell, Option.none))) (Nomm.n1 (A 0))

/-- An environment in which the callee is pure (its need, sure need and code do not matter: the call
is dropped). -/
def dropEnv : ShapeEnv where
  need _ := some NeedOrd.this
  sure _ := NeedOrd.none
  jet _ := false
  pure _ := some true
  cod _ := Option.none

/-- A set as a list (local: no proof reads it but the witness). -/
structure DropSet where
  l : List Nat

instance : HoonSet DropSet where
  empty := ⟨[]⟩
  toList s := s.l
  put s x := if x ∈ s.l then s else ⟨s.l ++ [x]⟩
  uni a b := ⟨a.l ++ b.l.filter (fun x => x ∉ a.l)⟩
  isEmpty s := s.l.isEmpty
  small s := s.l.all (· == 1)
  toNoun _ := A 0
  mem_empty x := by simp
  mem_put s x y := by
    show y ∈ (if x ∈ s.l then s else (⟨s.l ++ [x]⟩ : DropSet)).l ↔ y = x ∨ y ∈ s.l
    by_cases h : x ∈ s.l
    · simp only [h, if_true]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact h
        · exact h'
    · simp only [h, if_false, List.mem_append, List.mem_singleton]
      exact Or.comm
  mem_uni a b y := by
    show y ∈ a.l ++ b.l.filter (fun x => x ∉ a.l) ↔ _
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases h : y ∈ a.l <;> simp [h]
  isEmpty_iff s := by simp [List.isEmpty_iff]
  small_iff s := by simp
  toNoun_empty := rfl

/-- **`+run-shape` drops the call**: on the caller, from the start state, the laze is empty. -/
theorem dropShape :
    runShape (S := DropSet) dropEnv Option.none dropNomm GoalS.done ⟨0, HoonSet.empty⟩
      = some (noneL, ⟨0, HoonSet.empty⟩) := by
  rfl

/-- **The plain need is `%none`**, collapsed (`%must`) or not (`%may`), and baked. -/
theorem dropNeed (fuel : Nat) :
    lazeCollapse (S := DropSet) (fuel + 1) noneL Cape.no = some NeedOrd.none ∧
    lazeMay (S := DropSet) noneL Cape.no = some NeedOrd.none ∧
    bakeNeedOrd NeedOrd.none sockNo = NeedOrd.none := by
  refine ⟨?_, rfl, rfl⟩
  rfl

/-- **The callee is pure and total**: on every subject `+mink` ends on it at fuel `5`, with `0` or
`3`, and no crash. -/
theorem dropC_total (lib : Lib) (gul : Noun) (tm : Trace) (s : Noun) :
    minkF lib gul 5 tm s dropC = some (Tone.zero (if s = A 0 then A 0 else A 3)) := by
  by_cases h : s = A 0
  · subst h; rfl
  · simp [minkF, minkStep, dropC, tbind, eqCode, h]

/-- **`NeedCover` IS FALSE AT A DROPPED PURE CALL**: the plain need of `dropF` is `%none`
(`dropShape`, `dropNeed`), every subject fits `sockNo` and `Diff NeedOrd.none` holds of any two, but
at fuel `5` `+mink` ends on the subject `0` and runs out on `1`. -/
theorem not_needCover_drop (lib : Lib) : ¬ NeedCover lib sockNo NeedOrd.none dropF := by
  intro h
  have e := h (A 0) (A 1) trivial trivial trivial (A 0) 5 []
  have e0 : minkF lib (A 0) 5 [] (A 0) dropF = some (Tone.zero (A 0)) := rfl
  have e1 : minkF lib (A 0) 5 [] (A 1) dropF = Option.none := rfl
  rw [e0, e1] at e
  cases e

#check @dropShape
#check @dropNeed
#check @dropC_total
#check @not_needCover_drop
#print axioms not_needCover_drop
#print axioms dropShape

end Glue
end SkaModel
end Formalization
