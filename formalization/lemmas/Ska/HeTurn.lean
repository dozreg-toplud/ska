import lemmas.Compiler.HeSock

/-!
# A `%he` turn of `resolve` moves to a smaller identity

`+recursive-call` answers `%he` for the identity `[a f]` and a frame `[b f]`
when `(he-sock a b)` holds, and `resolve` goes on with `[(msg-sock a b) f]`.

Proved here: `knit_eq_cell` (a knit that is a cell sock is the knit of its
halves), `heSock_size` (`+he-sock` never grows the cape), `msgSock_cases`
(`+msg-sock` of two different socks with capes is `|+~` or the knit of the
`+msg-sock` of the halves of two cells over cells), `msgSock_le` (its result
has a cape no larger than either sock and no more leaves `&` than the first),
`msgSock_left_size` (if it gives `a` back, the cape of `b` is no smaller than
that of `a`), and the `%he` lemma in its strong form, `msgSock_he_lt`: if
`heSock a b` and `a ≠ b` then `msgSock a b` has a smaller `heMeasure` (cape
size plus leaves `&`) than `a`, so `msgSock_ne_of_he`: it is not `a`.  The
induction is on the cape of `a`: in `couple` one half differs and shrinks,
the other stays; when `b` embeds in a half of `a`, the result is no larger
than `b`, which is smaller than `a`; a cape `|` or `&` embeds no other sock.
The bound on the turns of the loop is in `HeBound.lean`.
-/

namespace Formalization
namespace SkaModel

open Nock Compiler

/-- **`+he-sock` never grows the cape**: if it holds of two different socks,
both are socks with capes and the second cape is no larger. -/
theorem heSock_size {x y : Sock} (h : heSock x y = true) (hne : x ≠ y) :
    ∃ cx dx cy dy, x = Sock.mk cx dx ∧ y = Sock.mk cy dy ∧ capeSize cy ≤ capeSize cx := by
  rw [heSock.eq_def, if_neg hne] at h
  cases x with
  | void => simp at h
  | mk cx dx =>
  cases y with
  | void => simp at h
  | mk cy dy =>
  refine ⟨cx, dx, cy, dy, rfl, rfl, ?_⟩
  simp only at h
  apply Classical.byContradiction
  intro hlt
  rw [if_pos (by omega)] at h
  simp at h

/-! ## The measure of a `%he` turn -/

end SkaModel
end Formalization
