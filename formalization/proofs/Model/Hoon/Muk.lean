module

public import core.Nock
public import proofs.Model.Fuel
public import proofs.Model.Hoon.Bits
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Link/Hoon/Muk.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- `+rol` of `+fe` with bloq `a`: roll the low `2 ^ a` bits of `d` left by
`c` blocks of `2 ^ b` bits. -/
def rolF (a b c d : Nat) : Nat :=
  let e := d % 2 ^ (2 ^ a)
  let f := 2 ^ (a - b)
  let g := c % f
  (e * 2 ^ (2 ^ b * g) ||| e / 2 ^ (2 ^ b * (f - g))) % 2 ^ (2 ^ a)

/-- One block of the loop of `+muk`: mix the 32-bit word `nb - i` of `key`
into `hi`. -/
def mukBlock (key nb i hi : Nat) : Nat :=
  let k1 := key / 2 ^ (2 ^ 5 * (nb - i)) % 2 ^ (2 ^ 5 * 1)
  let k1 := k1 * 0xcc9e2d51 % 2 ^ (2 ^ 5)
  let k1 := rolF 5 0 15 k1
  let k1 := k1 * 0x1b873593 % 2 ^ (2 ^ 5)
  let hi := hi ^^^ k1
  let hi := rolF 5 0 13 hi
  (hi * 5 % 2 ^ (2 ^ 5) + 0xe6546b64) % 2 ^ (2 ^ 5)

/-- `f i`, then `f (i - 1)`, ..., then `f 1`, applied to `x`. -/
def iterDown (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => iterDown f i (f (i + 1) x)

/-- The loop of `+muk`, from block counter `i` down to `0`. -/
def mukLoop (key nb : Nat) : Nat → Nat → Nat := iterDown (mukBlock key nb)

/-- The scrambling of a word `k1` of the key in `+muk`. -/
def mukK1 (k1 : Nat) : Nat := rolF 5 0 15 (k1 * 0xcc9e2d51 % 2 ^ 2 ^ 5) * 0x1b873593 % 2 ^ 2 ^ 5

/-- The last `tlen` bytes `tl` of the key mixed into `h1`, as the switch of
`+muk` does. -/
def mukTail (tl tlen h1 : Nat) : Nat :=
  if tlen = 3 then
    h1 ^^^ mukK1 (0 ^^^ tl / 2 ^ (2 ^ 3 * 2) % 2 ^ (2 ^ 3 * 1) * 2 ^ (2 ^ 0 * 16) ^^^
      tl / 2 ^ (2 ^ 3 * 1) % 2 ^ (2 ^ 3 * 1) * 2 ^ (2 ^ 0 * 8) ^^^
      tl / 2 ^ (2 ^ 3 * 0) % 2 ^ (2 ^ 3 * 1))
  else if tlen = 2 then
    h1 ^^^ mukK1 (0 ^^^ tl / 2 ^ (2 ^ 3 * 1) % 2 ^ (2 ^ 3 * 1) * 2 ^ (2 ^ 0 * 8) ^^^
      tl / 2 ^ (2 ^ 3 * 0) % 2 ^ (2 ^ 3 * 1))
  else if tlen = 1 then
    h1 ^^^ mukK1 (0 ^^^ tl / 2 ^ (2 ^ 3 * 0) % 2 ^ (2 ^ 3 * 1))
  else h1

/-- The finalizer `fmix32` of `+muk`. -/
def fmix32 (h : Nat) : Nat :=
  let h := h ^^^ h / 2 ^ (2 ^ 0 * 16)
  let h := h * 0x85ebca6b % 2 ^ 2 ^ 5
  let h := h ^^^ h / 2 ^ (2 ^ 0 * 13)
  let h := h * 0xc2b2ae35 % 2 ^ 2 ^ 5
  h ^^^ h / 2 ^ (2 ^ 0 * 16)

/-- `+muk`: the hash of the `len` low bytes of `key` with seed `syd`. -/
def mukF (syd len key : Nat) : Nat :=
  fmix32 (mukTail (key / 2 ^ (2 ^ 3 * (4 * (len / 4)))) (len &&& 3)
    (mukLoop key (len / 4) (len / 4) (syd % 2 ^ (2 ^ 5 * 1))) ^^^ len % 2 ^ (2 ^ 5 * 1))

end Hoon
end Formalization

end
