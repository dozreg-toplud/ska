import proofs.Sound.Analysis.HeTurn
import proofs.Sound.Analysis.AnaInv

/-!
# A `%he` turn of the `resolve` loop makes the subject sock smaller

A `%he` turn of `resolve` (`Ana.resolveStep`) happens at an identity `i` that
is not in the graph, after a miss of `+git:mi` at the loop's `orig`, when
`+recursive-call` answers `%he` with `[(msg-sock i.1 b) i.2]` for the subject
sock `b` of a frame of `i.2` on the stack with `(he-sock i.1 b)`.  The state
does not change across the turn.  The frames are in the graph (`SInv`), so
`b ≠ i.1`, and `msgSock_he_lt` of `HeTurn.lean` gives a new subject sock of
smaller `heMeasure` (cape size plus leaves `&`).

This is `recursiveCall_he_lt` (`recLoop_he` for the loop over the stack).  The
measure is a natural number, so turns `%he` in a row must end.  For example a call whose subject sock is `&+[5 6]`
(measure `2`) makes at most two turns `%he`.
-/

namespace Formalization
namespace SkaModel

open Nock Compiler

namespace Ana

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- `+recursive-call` answers `%he` only for a frame of the same formula on the
stack whose subject sock `+he-sock` embeds, with `+msg-sock` of the two. -/
theorem recLoop_he {he : Sock → Sock → Bool} {heOn : Bool} {g : Sock × Noun → Option Datum}
    {kid : Sock × Noun} : ∀ {stk : List (Sock × Noun)} {i : Sock × Noun},
    recLoop he heOn g kid stk = some (some (false, i)) →
    ∃ j ∈ stk, he kid.1 j.1 = true ∧ j.2 = kid.2 ∧ msgSock kid.1 j.1 = some i.1 ∧ i.2 = kid.2
  | [], _, h => by simp [recLoop] at h
  | j :: stk, i, h => by
    unfold recLoop at h
    split at h
    · obtain ⟨j', hj', a, b, c, d⟩ := recLoop_he h
      exact ⟨j', List.mem_cons_of_mem _ hj', a, b, c, d⟩
    · rename_i hf
      split at h
      · cases h
      · simp at h
      · split at h
        · rename_i hc
          simp only [Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨m, hm, -, rfl⟩ := h
          exact ⟨j, List.mem_cons_self, hc.2, (by simpa using hf : kid.2 = j.2).symm, hm, rfl⟩
        · obtain ⟨j', hj', a, b, c, d⟩ := recLoop_he h
          exact ⟨j', List.mem_cons_of_mem _ hj', a, b, c, d⟩

/-- **A `%he` answer of `+recursive-call` for an identity off the stack has a
smaller subject sock**, by `heMeasure`, and the same formula. -/
theorem recursiveCall_he_lt {th : Nat} {kid : Ident} {stk : List Ident} {g : Ident → Option Datum} {i : Ident}
    (h : recursiveCall heSock th kid stk g = some (some (false, i))) (hk : kid ∉ stk) :
    heMeasure i.1 < heMeasure kid.1 ∧ i.2 = kid.2 := by
  obtain ⟨j, hj, hhe, hf, hm, hi⟩ := recLoop_he h
  have hne : kid.1 ≠ j.1 := fun e => hk (by rw [show kid = j from Prod.ext e hf.symm]; exact hj)
  exact ⟨msgSock_he_lt hhe hne hm, hi⟩

end Ana

end SkaModel
end Formalization
