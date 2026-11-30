import lemmas.Compiler.EvalRend

/-!
# What the rendering half of `+mook` does not read

The gate `rend` and the cord of `+skip` run in the `|^` core of `+mook`, whose
subject holds the tone `ton`.  On a `%hunk` frame of a cell, on a `%spot`
frame, and in the cord of a long trace they never read it:

* `rend_hunk_ton`: `(soft path)` and `+smyt` are pulled from the context and
  slammed on the frame alone;
* `rend_spot_ton`: `(soft spot)`, `+smyt`, the gate `ud` (built on the
  subject, it pulls `+scow` from the context) and the loops of the tape
  interpolation (`rend_loop`, on any sample and context);
* `skip_msg_ton`: `+crip`, `+scow`, `+sub` and the interpolation loop.

`mookMsg_same`: the cord that `+eval-mook` makes (`mookMsgF`) is the cord of
`+skip` in layer 4: the two formulas pull `+crip`, `+scow` and `+sub` from
layer 4 at other axes of other subjects and run the same loop.

None of these needs the arms to return: both sides run the same calls.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon

/-- `rend` on a `%hunk` frame of a cell does not read the tone. -/
theorem rend_hunk_ton (ctx h t ton ton' : Noun) :
    rendSlam (C (A Tag.hunk) (C h t)) ton ctx = rendSlam (C (A Tag.hunk) (C h t)) ton' ctx := by
  unfold rendSlam
  conv => lhs; arg 2; unfold mook.rend.battery
  conv => rhs; arg 2; unfold mook.rend.battery
  simp only [nock_exec, Tag.hunk, if_true]
  conv => lhs; arg 2; unfold mook.rend.hunk
  conv => rhs; arg 2; unfold mook.rend.hunk
  simp [nock_exec]
  congr 1; funext p
  split <;> simp [nock_exec]

/-- `rend` on a `%spot` frame does not read the tone. -/
theorem rend_spot_ton (ctx dat ton ton' : Noun) :
    rendSlam (C (A Tag.spot) dat) ton ctx = rendSlam (C (A Tag.spot) dat) ton' ctx := by
  unfold rendSlam
  conv => lhs; arg 2; unfold mook.rend.battery
  conv => rhs; arg 2; unfold mook.rend.battery
  simp only [nock_exec, Tag.spot, Noun.atom.injEq, if_true, if_false,
    show ¬ (0x6b6e7568 = 0x746f7073) from by decide, show ¬ (0x65736f6c = 0x746f7073) from by decide,
    show ¬ (0x646e6168 = 0x746f7073) from by decide, show ¬ (0x6e61656d = 0x746f7073) from by decide]
  conv => lhs; arg 2; unfold mook.rend.spot
  conv => rhs; arg 2; unfold mook.rend.spot
  simp [nock_exec]
  congr 1; funext p
  split <;> simp [nock_exec, bind_bind_some, rend_loop, weldPair]

/-- The cord of `+skip` does not read the tone. -/
theorem skip_msg_ton (ctx ton ton' : Noun) (yel : Nat) :
    nock (C (A yel) (mookCore ton ctx)) mook.skip.msg = nock (C (A yel) (mookCore ton' ctx)) mook.skip.msg := by
  simp only [mook.skip.msg, mook.h6943fef9172a, mook.hdcffa01abc8b, mook.h6dc3efe67260, mook.h322288a84afa,
    mook.h9d5312e12a2d, mook.hb6eb91054c1b]
  simp [nock_exec, bind_bind_some, rend_loop, weldPair]

/-- The cord of `+eval-mook` on a `CorIn` core is the cord of `+skip` in
layer 4, at any tone of either. -/
theorem mookMsg_same (yel : Nat) (ton ton' cr : Noun) (hc : CorIn cr) :
    nock (C (A yel) (C eval_mook.battery (C ton (icore cr)))) mookMsgF =
      nock (C (A yel) (mookCore ton' layer4)) mook.skip.msg := by
  have h4 := hc.2.1
  have h1 := slot_tail_of (slot_tail_of (slot_tail_of h4 layer4_layer3) layer3_layer2) layer2_layer1
  simp only [read.layer2.axis, icore, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, nock_exec] at h4 h1
  simp only [mook.skip.msg, mook.h6943fef9172a, mook.hdcffa01abc8b, mook.h6dc3efe67260, mook.h322288a84afa,
    mook.h9d5312e12a2d, mook.hb6eb91054c1b, mookMsgF, eval_mook.loop1]
  simp [nock_exec, bind_bind_some, rend_loop, weldPair, h4, h1]

end Compiler
end Formalization
