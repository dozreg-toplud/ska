import lemmas.Ska.CompAboveX

/-!
# Nomms that compile alike: the `%7` parent of the proxy cases

README Gaps 12.2.  `runL` of `[7 p q]` runs `q` for the goal and then `p` for
the goal `q`'s run returns, and `runL` of `[4 p]` and of `[3 p]` ends, for
every goal, with a run of `p` and nothing after it.  So the two sides of

* `[7 a [7 b c]]` and `[7 [7 a b] c]` (`sameL_assoc`),
* `[7 a [4 p]]` and `[4 [7 a p]]` (`sameL_n7_n4`),
* `[7 a [3 p]]` and `[3 [7 a p]]` (`sameL_n7_n3`)

run the same steps of the compiler from every state for every goal, and they
compute the same product (`SameL`).  `SameL` is a congruence for `%7`, `%4`
and `%3`, whose runs read their parts only through `runL` of the parts.  The
final pass reads the nomm only through its run and its product, so the
contract carries over (`finishLF_bellContractSame`, through `RunOKU.congr`).

This gives the special theorems of `[7 [4 p] q]` and `[7 [3 p] q]` the `%7`
parent in both places: `finishLF_bellContract74S` covers every nomm that
`SameL` relates to `[7 [4 p] q]` with `p` and `q` in `FragX`, for example
`[7 [0 2] [7 [4 [0 3]] [6 [5 [0 1] [1 6]] [0 1] [1 5]]]]` (an outer `%7`
whose first step is a slot: it is `[7 [4 [7 [0 2] [0 3]]] q]`) and
`[7 [7 [4 [0 3]] [6 [0 1] [0 1] [1 0]]] [1 0]]` (an outer `%7` whose last
step is a constant: it is `[7 [4 [0 3]] [7 [6 ...] [1 0]]]`).  It does not
give `%6`, cons, `%5` or `%10` as parents: their runs read the syntax of their
parts (`+past`, `+fork`, `+sect`), and the run of a branch that makes a proxy
needs the relation of README Gaps 12.2.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **Two nomms that compile alike and compute alike**: the same run of
`runL` for every goal and region from every state, the same product on every
subject, and the same number of `%6`. -/
structure SameL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (nm nm' : Nomm) :
    Prop where
  run : ∀ (goal : CGoalL S) (region : List Nat), (runL nm goal region : CM Map (NextL S)) = runL nm' goal region
  eval : ∀ s, pureEval nm s = pureEval nm' s
  six : sixCount nm = sixCount nm'

theorem SameL.symm {nm nm' : Nomm} (h : SameL S Map nm nm') : SameL S Map nm' nm :=
  ⟨fun g r => (h.run g r).symm, fun s => (h.eval s).symm, h.six.symm⟩

/-! ## The runs -/

theorem runL_n7_assoc (a b c : Nomm) (goal : CGoalL S) (region : List Nat) :
    (runL (Nomm.n7 a (Nomm.n7 b c)) goal region : CM Map (NextL S)) =
      runL (Nomm.n7 (Nomm.n7 a b) c) goal region := by
  simp only [runL_n7, bind_assoc]

theorem runL_n4_next (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    (runL (Nomm.n4 p) (CGoalL.next laz th) region : CM Map (NextL S)) = (do
      let a ← collapseLazyAtomL ⟨laz, th⟩
      let (pro, th') ← collPick th a
      let arg ← re
      let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
      runL p (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region) := by
  conv => lhs; unfold runL
  rfl

theorem runL_n3_done (p : Nomm) (region : List Nat) :
    (runL (Nomm.n3 p) (CGoalL.done : CGoalL S) region : CM Map (NextL S)) = (do
      let (o0, o1) ← doneBlocks
      let r ← re
      let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
      runL p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region) := by
  conv => lhs; unfold runL

theorem runL_n3_pick (p : Nomm) (z o : Jmp) (region : List Nat) :
    (runL (Nomm.n3 p) (CGoalL.pick z o : CGoalL S) region : CM Map (NextL S)) = (do
      let r ← re
      let oc ← emit ⟨[], [], Termin.clq r z o⟩
      runL p (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region) := by
  conv => lhs; unfold runL

theorem runL_n3_next (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    (runL (Nomm.n3 p) (CGoalL.next laz th) region : CM Map (NextL S)) =
      if noneEquivalentL laz then runL p (CGoalL.next laz th) region else (do
        let a ← collapseLazyAtomL ⟨laz, th⟩
        match a with
        | Option.none => fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← forl r o
            let r' ← re
            let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
            runL p (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region) := by
  conv => lhs; unfold runL
  rfl

/-! ## The relation -/

theorem sameL_assoc (a b c : Nomm) : SameL S Map (Nomm.n7 a (Nomm.n7 b c)) (Nomm.n7 (Nomm.n7 a b) c) :=
  ⟨runL_n7_assoc a b c, fun s => by
    show (pureEval a s).bind (fun x => (pureEval b x).bind (pureEval c)) =
      ((pureEval a s).bind (pureEval b)).bind (pureEval c)
    cases pureEval a s <;> rfl, by simp only [sixCount]; omega⟩

/-! ## The final pass -/

/-- `[7 [7 [4 [0 3]] [6 [0 1] [0 1] [1 0]]] [1 0]]`, not covered before (an
outer `%7` whose last step is a constant), meets every hypothesis of
`finishLF_bellContract74S` on the formula: it compiles and computes as
`[7 [4 [0 3]] [7 [6 [0 1] [0 1] [1 0]] [1 0]]]`, whose second part is in
`FragX` (`FragX.seven`, `[1 0]` having no `%6`). -/
example : SameL S Map (Nomm.n7 (Nomm.n7 (Nomm.n4 (Nomm.n0 3)) (Nomm.n6 (Nomm.n0 1) (Nomm.n0 1) (Nomm.n1 (A 0))))
      (Nomm.n1 (A 0)))
      (Nomm.n7 (Nomm.n4 (Nomm.n0 3)) (Nomm.n7 (Nomm.n6 (Nomm.n0 1) (Nomm.n0 1) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)))) ∧
    FragX (S := S) (Nomm.n0 3) ∧
    FragX (S := S) (Nomm.n7 (Nomm.n6 (Nomm.n0 1) (Nomm.n0 1) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) ∧
    (Nomm.n7 (Nomm.n7 (Nomm.n4 (Nomm.n0 3)) (Nomm.n6 (Nomm.n0 1) (Nomm.n0 1) (Nomm.n1 (A 0))))
      (Nomm.n1 (A 0))).pure = true ∧
    sixCount (Nomm.n7 (Nomm.n7 (Nomm.n4 (Nomm.n0 3)) (Nomm.n6 (Nomm.n0 1) (Nomm.n0 1) (Nomm.n1 (A 0))))
      (Nomm.n1 (A 0))) ≤ 255 :=
  ⟨(sameL_assoc _ _ _).symm, FragX.frag fun _ => trivial,
    FragX.seven (fun _ => trivial)
      (FragX.six (FragX.frag fun _ => trivial) (FragX.frag fun _ => trivial) (FragX.frag fun _ => trivial)),
    rfl, by decide⟩

/-- `[6 [0 1] [7 [4 [0 3]] [0 1]] [1 0]]` makes no proxy (its raw blocks:
the `%4` writes the register of the `don` block directly, `[inc v3 v2]` hop
to `[don v2]`) and is in `FragX` (`FragX.six` over `FragX.seven`), so
`finishLF_bellContractXU` covers it. -/
example : FragX (S := S) (Nomm.n6 (Nomm.n0 1) (Nomm.n7 (Nomm.n4 (Nomm.n0 3)) (Nomm.n0 1)) (Nomm.n1 (A 0))) :=
  FragX.six (FragX.frag fun _ => trivial) (FragX.seven (fun _ => trivial) (FragX.four (FragX.frag fun _ => trivial)))
    (FragX.frag fun _ => trivial)

end Comp
end SkaModel
end Formalization
