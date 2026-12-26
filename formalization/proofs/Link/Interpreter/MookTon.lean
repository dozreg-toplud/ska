import proofs.Link.Interpreter.EvalRend
import proofs.generated.Pill.Arms
import proofs.generated.Pill.Cuts
import proofs.Nock.KernelRfl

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

`skip_msg_some`: the cord of `+skip` returns, given that `+scow %ud` returns
a tape (`+crip` is `+rap` of `+cat`: `crip_arm_eq`, `rap_arm_eq`, `rap_loop`).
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
  simp only [nock_exec, Tag.hunk, ite_true]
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
  simp only [nock_exec, Tag.spot, Noun.atom.injEq, ite_true, ite_false,
    show ¬ (0x6b6e7568 = 0x746f7073) from by decide, show ¬ (0x65736f6c = 0x746f7073) from by decide,
    show ¬ (0x646e6168 = 0x746f7073) from by decide, show ¬ (0x6e61656d = 0x746f7073) from by decide]
  conv => lhs; arg 2; unfold mook.rend.spot
  conv => rhs; arg 2; unfold mook.rend.spot
  simp [nock_exec]
  congr 1; funext p
  split <;> simp [nock_exec, bind_bind_some, rend_loop, weldPair]

/-- The cord of `+skip` is the noun that `proofs/generated/tools/pillarms/cuts.tsv` declares (`skipMsg`); it holds the
loop of the tape interpolation, `rendLoop`, as `rend` does. -/
theorem skip_msg_cut : mook.skip.msg = skipMsg := by kernel_rfl

theorem rend_loop_cut : mook.rend.loop = rendLoop := by kernel_rfl

/-- The cord of `+skip` does not read the tone. -/
theorem skip_msg_ton (ctx ton ton' : Noun) (yel : Nat) :
    nock (C (A yel) (mookCore ton ctx)) mook.skip.msg = nock (C (A yel) (mookCore ton' ctx)) mook.skip.msg := by
  simp only [skip_msg_cut, skipMsg, ← rend_loop_cut]
  simp [nock_exec, bind_bind_some, rend_loop, weldPair]

/-- The cord of `+eval-mook` on a `CorIn` core is the cord of `+skip` in
layer 4, at any tone of either. -/
theorem mookMsg_same (yel : Nat) (ton ton' cr : Noun) (hc : CorIn cr) :
    nock (C (A yel) (C eval_mook.battery (C ton (icore cr)))) mookMsgF =
      nock (C (A yel) (mookCore ton' layer4)) mook.skip.msg := by
  have h4 := hc.2.1
  have h1 := slot_tail_of (slot_tail_of (slot_tail_of h4 layer4_layer3) layer3_layer2) layer2_layer1
  simp only [read.layer2.axis, icore, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, nock_exec] at h4 h1
  simp only [skip_msg_cut, skipMsg, ← rend_loop_cut, mookMsgF, eval_mook.loop1]
  simp [nock_exec, bind_bind_some, rend_loop, weldPair, h4, h1]

/-! ## The cord returns -/

/-- The battery of the gate `+rap` of layer 2, with `+cat` at `cat.axis`. -/
def rapBat : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A cat.axis) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 13) (C (A 0) (A 27))) (C (A 0) (A 1))))))))))) (C (A 0) (A 2)))))))))))

/-- The arm `+rap`: the gate on `rapBat`, under a `%fast` hint. -/
theorem rap_arm_eq : armtab.«s15/rap».arm = C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) rapBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x706172) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1))))) := by
  kernel_rfl

/-- The arm `+crip`: `(rap 3 a)`, `+rap` pulled from layer 2. -/
theorem crip_arm_eq : armtab.«s13/crip».arm = C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A armtab.«s15/rap».cax) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) := by
  kernel_rfl

/-- A list of atoms, `~`-terminated. -/
def IsTape : Noun → Prop
  | Noun.atom a => a = 0
  | Noun.cell (Noun.atom _) t => IsTape t
  | Noun.cell (Noun.cell _ _) _ => False

theorem isTape_tape : ∀ l : List Nat, IsTape (tape l)
  | [] => rfl
  | x :: xs => by simp only [tape, listNoun] at *; exact isTape_tape xs

theorem isTape_weldNoun (b : Noun) (hb : IsTape b) : ∀ a, IsTape a → IsTape (weldNoun a b)
  | Noun.atom _, _ => hb
  | Noun.cell (Noun.atom _) t, h => isTape_weldNoun b hb t h
  | Noun.cell (Noun.cell _ _) _, h => h.elim

/-- `+rap` returns an atom on every tape. -/
theorem rap_loop (c : Noun) (hc : CatIn c)
    (a : Nat) : ∀ t, IsTape t → ∃ v, nock (C rapBat (C (C (A a) t) c)) rapBat = some (A v)
  | Noun.atom n, h => by
    simp only [IsTape] at h; subst h
    exact ⟨0, by nock_open rapBat; simp [nock_exec]⟩
  | Noun.cell (Noun.atom x) t, h => by
    obtain ⟨v, hv⟩ := rap_loop c hc a t h
    refine ⟨v * 2 ^ (2 ^ a * metF a x) + x, ?_⟩
    nock_open rapBat
    simp [nock_exec, hc.1, hv, cat_gate c hc.2]
  | Noun.cell (Noun.cell _ _) _, h => h.elim

theorem rap_isSome (c : Noun) (hc : CatIn c) (a : Nat) (t : Noun) (ht : IsTape t) :
    (nock (C rapBat (C (C (A a) t) c)) rapBat).isSome := by
  obtain ⟨v, hv⟩ := rap_loop c hc a t ht
  rw [hv]; rfl

/-- The cord of `+skip` returns when `+scow %ud` returns a tape: `+sub`,
the interpolation loop, and `+crip` through `+rap` and `+cat` return on what
they get. -/
theorem skip_msg_some (ctx l2 l1 ton : Noun)
    (hcrip : slot? armtab.«s13/crip».cax ctx = some armtab.«s13/crip».arm)
    (hscow : slot? scow.axis ctx = some scow.arm) (hl2 : slot? mook.layer2.axis ctx = some l2)
    (hl1 : slot? 3 l2 = some l1) (hsb : SubIn l1)
    (hrap : slot? armtab.«s15/rap».cax l2 = some armtab.«s15/rap».arm) (hcat : CatIn l2)
    (hsc : ∀ m, ∃ l, nock (C scow.battery (C (C (A 0x6475) (A m)) ctx)) scow.battery = some (tape l))
    (yel : Nat) (hy : 1024 < yel) :
    (nock (C (A yel) (mookCore ton ctx)) mook.skip.msg).isSome := by
  have hl1' := slot_tail_of hl2 hl1
  have hsub := sub_gate l1 hsb.2 1024 yel (by omega)
  obtain ⟨l, hl⟩ := hsc (yel - 1024)
  simp only [armtab.«s13/crip».cax, scow.axis, mook.layer2.axis, Nat.reduceMul, Nat.reduceAdd] at hcrip hscow hl2 hl1'
  simp only [skip_msg_cut, skipMsg, ← rend_loop_cut]
  simp only [nock_exec, bind_bind_some, rend_loop, weldPair, hcrip, hscow, hl1', scow_arm, sub_arm, hsb.1, hsub, hl,
    Option.bind_some]
  rw [crip_arm_eq]
  simp only [nock_exec, Option.bind_some, hl2, hrap, rap_arm_eq]
  exact rap_isSome l2 hcat 3 _
    (by simp only [IsTape]; exact isTape_weldNoun _ (by simp [IsTape]) _ (isTape_tape l))
end Compiler
end Formalization
