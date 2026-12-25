import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Interpreter/Mink.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

/-- The arms of `hoon.hoon` that the models take as given. -/
structure Lib where
  /-- `(gate sample)`: the product of slamming a gate, `none` on a crash. -/
  slam : Noun → Noun → Option Noun
  /-- `((soft tank) n)`: `none` is `~`. -/
  softTank : Noun → Option Noun
  /-- `+rend:mook` on a frame other than `[%mean ^]`. -/
  rendBase : Nat → Noun → Option Noun
  /-- `(crip "[skipped {(scow %ud n)} frames]")`. -/
  skipMsg : Nat → Noun

/-- `?.  ?=(%0 -.x)  x`: go on with the product if the tone is `%0`, else
return the tone. -/
def tbind (x : Option Tone) (k : Noun → Option Tone) : Option Tone :=
  match x with
  | none => none
  | some (Tone.zero p) => k p
  | some t => some t

/-- One level of `+mink`: `go` runs the subformulas, with the trace it is
given.  The cases are those of the `?+` in `+mink`, in its order; anything
else is `[%2 trace]`.  The `.*` at the end of the two cases of `%11` is the
product of the hinted formula. -/
def minkStep (lib : Lib) (gul : Noun) (go : Trace → Noun → Noun → Option Tone)
    (trace : Trace) (s f : Noun) : Option Tone :=
  match f with
  | Noun.cell (Noun.cell a b) c =>
      tbind (go trace s (C a b)) fun ph =>
        tbind (go trace s c) fun pt => some (Tone.zero (C ph pt))
  | Noun.cell (Noun.atom 0) (Noun.atom axis) =>
      match slot? axis s with
      | none => some (Tone.two trace)
      | some p => some (Tone.zero p)
  | Noun.cell (Noun.atom 1) k => some (Tone.zero k)
  | Noun.cell (Noun.atom 2) (Noun.cell b c) =>
      tbind (go trace s b) fun s' =>
        tbind (go trace s c) fun f' => go trace s' f'
  | Noun.cell (Noun.atom 3) b =>
      tbind (go trace s b) fun p => some (Tone.zero (wut p))
  | Noun.cell (Noun.atom 4) b =>
      tbind (go trace s b) fun p =>
        match p with
        | Noun.cell _ _ => some (Tone.two trace)
        | Noun.atom a => some (Tone.zero (A (a + 1)))
  | Noun.cell (Noun.atom 5) (Noun.cell b c) =>
      tbind (go trace s b) fun x =>
        tbind (go trace s c) fun y => some (Tone.zero (eqCode x y))
  | Noun.cell (Noun.atom 6) (Noun.cell b (Noun.cell c d)) =>
      tbind (go trace s b) fun t =>
        match t with
        | Noun.atom 0 => go trace s c
        | Noun.atom 1 => go trace s d
        | _ => some (Tone.two trace)
  | Noun.cell (Noun.atom 7) (Noun.cell b c) =>
      tbind (go trace s b) fun s' => go trace s' c
  | Noun.cell (Noun.atom 8) (Noun.cell b c) =>
      tbind (go trace s b) fun h => go trace (C h s) c
  | Noun.cell (Noun.atom 9) (Noun.cell (Noun.atom axis) c) =>
      tbind (go trace s c) fun core =>
        match slot? axis core with
        | none => some (Tone.two trace)
        | some arm => go trace core arm
  | Noun.cell (Noun.atom 10) (Noun.cell (Noun.cell (Noun.atom axis) v) tgt) =>
      if axis = 0 then some (Tone.two trace) else
      tbind (go trace s tgt) fun t =>
        tbind (go trace s v) fun x =>
          match edit? axis x t with
          | none => some (Tone.two trace)
          | some r => some (Tone.zero r)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom _) nx) =>
      tbind (go trace s nx) fun p => some (Tone.zero p)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom tag) clue) nx) =>
      tbind (go trace s clue) fun c =>
        tbind (go (if stopTag tag then (tag, c) :: trace else trace) s nx) fun p =>
          some (Tone.zero p)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.cell _ _) clue) nx) =>
      -- a tag that is a cell is none of the tags that leave a frame
      tbind (go trace s clue) fun _ =>
        tbind (go trace s nx) fun p => some (Tone.zero p)
  | Noun.cell (Noun.atom 12) (Noun.cell ref path) =>
      tbind (go trace s ref) fun r =>
        tbind (go trace s path) fun p =>
          if gul = A 0 then some (Tone.two trace) else
          (lib.slam gul (C r p)).bind fun res =>
            (scryDecode res).bind fun d =>
              match d with
              | ScryRes.block => some (Tone.one p)
              | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r p) :: trace))
              | ScryRes.val v => some (Tone.zero v)
  | _ => some (Tone.two trace)

/-- `+mink` with fuel: `minkF lib gul n trace s f` is the inner loop of
`(mink [s f] gul)` with the trace `trace`, given `n` levels of recursion. -/
def minkF (lib : Lib) (gul : Noun) : Nat → Trace → Noun → Noun → Option Tone
  | 0 => fun _ _ _ => none
  | n + 1 => minkStep lib gul (minkF lib gul n)

/-- `+mink` returns `r` on `[s f]`, from the trace `trace`. -/
def Mink (lib : Lib) (gul : Noun) (trace : Trace) (s f : Noun) (r : Tone) : Prop :=
  ∃ n, minkF lib gul n trace s f = some r

end SkaModel
end Formalization
