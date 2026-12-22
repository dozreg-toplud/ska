import lemmas.Run.Model.Ska.NommSem

/-! # The reference over answers

`nommStepA`, `nommA`: the text of `nommStep`, `nommF` (`NommSem.lean`) with two changes.

1. A direct call is not run in the code table: it is ASKED (`ask`), as an indirect call is asked of `mk`.  The
   answers come by fuel (`CallAns.ask`, `CallAns.askN`), and nothing couples them to the fuel of the nomm that
   asks.
2. `[%mean p b q body k]` pushes the frame that the answers give (`CallAns.frm b k trap`), where `nommStep` pushes
   `(Tag.mean, trap)`.

At the answers of the reference itself (`CallAns.ref`, `lemmas/Run/NommAFacts.lean`: a direct call answered by
`nommF` of the callee with the fuel below, an indirect call by `minkF`, the frame `(Tag.mean, trap)`) `nommA` IS
`nommF` at every fuel (`nommA_ref`).  The scry gate is a parameter, as in `nommF`.

Who reads it (2026-12-22): the walk of (RUN) after its port to answers (`lemmas/RunS`), the converse of the
contract (`lemmas/Bwd`: two total answers), the forward induction of the assembly (`lemmas/Fin`: the indirect
calls answered by `minkF` below a bound), the reference instrumented with the frames of the code (`frm`).

Track BWD (Fable 5.2), 2026-12-22.  A definition file: no proof. -/

namespace Formalization
namespace SkaModel

open Nock

/-- **The answers of the calls, and the frame of `%mean`.**  `ask n t x b`: a direct call of the bell `b` on the
subject `x` in the trace `t`, with the fuel `n`.  `askN n t u f`: an indirect call of the formula `f` on `u`.
`frm b k trap`: the frame that `[%mean p b q body k]` pushes for the trap `trap`; by default the frame of the
reference. -/
structure CallAns where
  ask : Nat → Trace → Noun → Bell → Option Tone
  askN : Nat → Trace → Noun → Noun → Option Tone
  frm : Bell → Option Noun → Noun → Frame := fun _ _ trap => (Tag.mean, trap)

/-- One level of the semantics of a nomm over answers: the text of `nommStep` with two changes.  A direct call is
asked of `ask` (not run in a code table); `[%mean p b q body k]` pushes the frame `frm b k trap` (not
`(Tag.mean, trap)`).  `go` runs a sub-nomm, `mk` answers an indirect call. -/
def nommStepA (lib : Lib) (gul : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (go : Trace → Noun → Nomm → Option Tone) (mk : Trace → Noun → Noun → Option Tone)
    (frm : Bell → Option Noun → Noun → Frame)
    (trace : Trace) (s : Noun) : Nomm → Option Tone
  | Nomm.cons p q =>
      tbind (go trace s p) fun a => tbind (go trace s q) fun b => some (Tone.zero (C a b))
  | Nomm.n0 axis =>
      match slot? axis s with
      | none => some (Tone.two trace)
      | some p => some (Tone.zero p)
  | Nomm.n1 k => some (Tone.zero k)
  | Nomm.n2 p q none =>
      tbind (go trace s p) fun s' => tbind (go trace s q) fun f' => mk trace s' f'
  | Nomm.n2 p q (some (b, _)) =>
      tbind (go trace s p) fun s' => tbind (go trace s q) fun _ =>
        ask trace s' b
  | Nomm.n3 p => tbind (go trace s p) fun x => some (Tone.zero (wut x))
  | Nomm.n4 p => tbind (go trace s p) fun x =>
      match x with
      | Noun.cell _ _ => some (Tone.two trace)
      | Noun.atom a => some (Tone.zero (A (a + 1)))
  | Nomm.n5 p q => tbind (go trace s p) fun x => tbind (go trace s q) fun y =>
      some (Tone.zero (eqCode x y))
  | Nomm.n6 p q r => tbind (go trace s p) fun t =>
      match t with
      | Noun.atom 0 => go trace s q
      | Noun.atom 1 => go trace s r
      | _ => some (Tone.two trace)
  | Nomm.n7 p q => tbind (go trace s p) fun s' => go trace s' q
  | Nomm.n10 a v q =>
      if a = 0 then some (Tone.two trace) else
      tbind (go trace s q) fun t => tbind (go trace s v) fun x =>
        match edit? a x t with
        | none => some (Tone.two trace)
        | some r => some (Tone.zero r)
  | Nomm.n11s _ q _ => tbind (go trace s q) fun p => some (Tone.zero p)
  | Nomm.n11d tag h q _ => tbind (go trace s h) fun c =>
      tbind (go (if stopTag tag then (tag, c) :: trace else trace) s q) fun p =>
        some (Tone.zero p)
  | Nomm.n12 p q =>
      tbind (go trace s p) fun r => tbind (go trace s q) fun path =>
        if gul = A 0 then some (Tone.two trace) else
        (lib.slam gul (C r path)).bind fun res => (scryDecode res).bind fun d =>
          match d with
          | ScryRes.block => some (Tone.one path)
          | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r path) :: trace))
          | ScryRes.val v => some (Tone.zero v)
  | Nomm.mean p b q _ k => tbind (go trace s p) fun trap =>
      tbind (go (frm b k trap :: trace) s q) fun x => some (Tone.zero x)

/-- The semantics of a nomm over the answers `ans`, with fuel. -/
def nommA (lib : Lib) (gul : Noun) (ans : CallAns) : Nat → Trace → Noun → Nomm → Option Tone
  | 0 => fun _ _ _ => none
  | n + 1 => nommStepA lib gul (ans.ask n) (nommA lib gul ans n) (ans.askN n) ans.frm

end SkaModel
end Formalization
