import proofs.Sound.Run.BellsWalk
import proofs.Sound.Optimizer.OptRets

/-! # The emitted code is well formed as to products in parts: the statement

`RetsWf R s blocks` (`proofs/Model/Ska/RtlBehind.lean`) says of the code of one function: in every block the `%rtl`
ops stand right behind their calls, as many as the callee's shape `R` has registers past the first and with the
indices in order, and the end of the block fits the shape `s` of the function.  The files `RetsEmit*.lean` prove it
for the code that the emission leaves (the input of `+optimize`), with

* `R b := (env.rets b).getD Rets.one`, the table that `+callee-rets` reads;
* `s := env.mine` for the code by registers (`member`), and `s := Rets.one` for the code by the whole subject
  (`+compile-unary`).

No premise on the environment, the nomm or the state is needed.

## The attempt to refute it

What was tried before the proof, each time looking for a run of the emission whose blocks break a clause.

(a) *Ops put behind a body that ends in a call with parts.*  `+soft-emit` writes the block `head` of an entry again as
`hed.body ++ ops`.  If `hed.body` could end in a call that still awaits a `%rtl`, the ops would part the two.  It
cannot: a call with parts and its `%rtl` ops are written by ONE `+emit` (`recvBlock`, `monoBlocksR`, kind 0 of
`+soft-emit`), so every body that stands in the block map is complete, and the walk behind a complete body awaits
nothing.  Taking `head` to be the block of the call itself, `[%cal b v r0] [%rtl 1 r1]`, the body becomes
`[%cal b v r0] [%rtl 1 r1] ops`, which has the clause.

(b) *Ops put in front of a body.*  `+add-ops` writes `ops ++ body`, where `body` would break the clause only if it began
with an `%rtl` of the block before.  No block begins with one, since a complete body does not
(`rtlGo R 1 0 (%rtl ..)` is `false`), and `+insert-hop` moves a body whole.  The ops it puts are moves, fetches,
immediates and conses.

(c) *The block `plain` written again by kind 0 of `+soft-emit`.*  The number of its `%rtl` ops comes from `ret.s`, and
the clause reads `R b.s`.  An entry with `ret.s = [~ ~]` and `R b.s = ~` would break it.  `+soft-new` is called with
the `ret` that `+callee-rets` gave for the same bell, and `+soft-ask`, `+soft-bond` keep both.  With a memo key
`+callee-rets` gives `~` whatever the table says, the op is a `%cam`, and the entry holds `~`: no `%rtl` is written and
none is awaited.  So the entries need a clause of their own, `softOK` below, and this is the only place where the walk
carries more than the blocks.

(d) *`+soft-back`.*  At a pair the block ends in `[%dox v mine]` with `v` from `+rets-regs` of `mine`, so `v` has as many
registers as `mine`.  The subject version is called by `%csl` or `%csf`, which returns one noun and awaits nothing, and
`+conv` makes `%cel`, `%hed`, `%tal`, `%mov`.  At `~` the end is `%jsp` or `%jsf`, which the clause allows at `~` only.

(e) *A tail call to a callee of another shape.*  `+jump-op` stands behind the test `=(ret mine)`, with `ret` from the
table.  In the code by the whole subject the test is the pattern `ret = ~`, and the function returns one noun.

(f) *A `%don` in a function that returns in parts.*  `[%3]`, `[%4]`, `[%5]` at the goal `%done` make a `%don`.  At a
pair these are a crash (no loobean and no atom has the pairs of a shape), so no code comes out.  The other
sources of a `%don`, `+simple-next` and `[%1]`, go by `+done-next` at a pair.  The case `[%1]` of the soft walk runs the
walk with no soft calls at `[%1]`, whose own shape is `~`: at `%done` only where `mine` is `~`.  (`callBlockL`, which
jumps with no test of the shape, is not reached from either walk.)

(g) *A callee without an entry.*  `R` gives `~` for it, and a call of it would be written with the shape that
`+callee-rets` answers: that answer is the crash `%rets-missing-callee`, so no such call is written.  With a memo key
the answer is `~` and the op awaits nothing. -/

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Opt

/-- What the clause is read against: the table of shapes and the shape of the function. -/
structure Par where
  R : Shapes
  s : Rets

/-- The op is no call that awaits `%rtl` ops and no `%rtl`. -/
def opOK (_ : Par) (p : Pole) : Prop := opCls p = OpCls.plain

/-- The body is complete: every `%rtl` stands right behind its call and none is awaited. -/
def bodyOK (P : Par) (l : List Pole) : Prop := rtlGo P.R 1 0 l = true

/-- The end fits the shape of the function. -/
def finOK (P : Par) (t : Termin) : Prop := retsFin P.R P.s t = true

def blobOK (P : Par) (b : Blob) : Prop := finOK P b.fin ∧ bodyOK P b.body

/-- The clause for every block of the map. -/
def BlocksOK {Map : Type → Type} [HoonMap Map] (P : Par) (blocks : Map Blob) : Prop :=
  ∀ o b, HoonMap.get blocks o = some b → blobOK P b

theorem BlocksOK.wf {Map : Type → Type} [HoonMap Map] {P : Par} {blocks : Map Blob} (h : BlocksOK P blocks) :
    RetsWf P.R P.s blocks := fun o b e => ⟨(h o b e).2, (h o b e).1⟩

/-- The entry of a soft call of kind `%call` holds the shape its callee returns in: the table's with no memo
key, `~` with one. -/
def softOK (P : Par) (c : SoftCall) : Prop :=
  c.kin = 0 → match c.key with
    | Option.none => P.R c.b = c.ret
    | some _ => c.ret = Rets.one

def SoftsOK {Map : Type → Type} [HoonMap Map] (P : Par) (soft : Map SoftCall) : Prop :=
  ∀ o c, HoonMap.get soft o = some c → softOK P c

/-- The table of shapes is the one that `+callee-rets` reads. -/
def EnvR (P : Par) (env : CallEnv) : Prop := ∀ b r, env.rets b = some r → P.R b = r

theorem BlocksOK.empty {Map : Type → Type} [HoonMap Map] (P : Par) :
    BlocksOK P (HoonMap.empty : Map Blob) := fun o b e => by
  rw [HoonMap.get_empty] at e; exact nomatch e

theorem SoftsOK.empty {Map : Type → Type} [HoonMap Map] (P : Par) :
    SoftsOK P (HoonMap.empty : Map SoftCall) := fun o c e => by
  rw [HoonMap.get_empty] at e; exact nomatch e

theorem BlocksOK.put {Map : Type → Type} [HoonMap Map] {P : Par} {blocks : Map Blob} (h : BlocksOK P blocks)
    {o : Nat} {b : Blob} (hb : blobOK P b) : BlocksOK P (HoonMap.put blocks o b) := by
  intro o' b' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hb
  · exact h o' b' e

theorem BlocksOK.del {Map : Type → Type} [HoonMap Map] {P : Par} {blocks : Map Blob} (h : BlocksOK P blocks)
    (o : Nat) : BlocksOK P (HoonMap.del blocks o) := by
  intro o' b' e
  rw [HoonMap.get_del] at e
  split at e
  · exact nomatch e
  · exact h o' b' e

theorem SoftsOK.put {Map : Type → Type} [HoonMap Map] {P : Par} {soft : Map SoftCall} (h : SoftsOK P soft)
    {o : Nat} {c : SoftCall} (hc : softOK P c) : SoftsOK P (HoonMap.put soft o c) := by
  intro o' c' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hc
  · exact h o' c' e

theorem SoftsOK.del {Map : Type → Type} [HoonMap Map] {P : Par} {soft : Map SoftCall} (h : SoftsOK P soft)
    (o : Nat) : SoftsOK P (HoonMap.del soft o) := by
  intro o' c' e
  rw [HoonMap.get_del] at e
  split at e
  · exact nomatch e
  · exact h o' c' e

/-! ## Bodies -/

/-- Plain ops behind a body change nothing. -/
theorem rtlGo_append_plain (R : Shapes) {m : List Pole} (hm : ∀ p ∈ m, opCls p = OpCls.plain) :
    ∀ (l : List Pole) (i n : Nat), rtlGo R i n (l ++ m) = rtlGo R i n l
  | [], i, 0 => by rw [List.nil_append, rtlGo_plain R m i hm]; simp [rtlGo]
  | [], i, n + 1 => by
    cases m with
    | nil => rfl
    | cons p m => rw [List.nil_append, rtlGo_cons, hm p List.mem_cons_self]; simp [rtlGo, rtlNext]
  | p :: l, i, n => by
    rw [List.cons_append, rtlGo_cons, rtlGo_cons]
    cases rtlNext R i n (opCls p) with
    | none => rfl
    | some x => exact rtlGo_append_plain R hm l x.1 x.2

/-- Plain ops in front of a body change nothing. -/
theorem rtlGo_plain_append (R : Shapes) (m : List Pole) :
    ∀ (l : List Pole) (i : Nat), (∀ p ∈ l, opCls p = OpCls.plain) → rtlGo R i 0 (l ++ m) = rtlGo R i 0 m
  | [], _, _ => rfl
  | p :: l, i, h => by
    rw [List.cons_append, rtlGo_cons, h p List.mem_cons_self]
    exact rtlGo_plain_append R m l i fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The walk reads the classes only. -/
theorem rtlGo_cls (R : Shapes) : ∀ (l l' : List Pole) (i n : Nat), l.map opCls = l'.map opCls →
    rtlGo R i n l = rtlGo R i n l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | p :: l, p' :: l', i, n, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [rtlGo_cons, rtlGo_cons, h.1]
    cases rtlNext R i n (opCls p') with
    | none => rfl
    | some x => exact rtlGo_cls R l l' x.1 x.2 h.2

/-- The ops of `rtls`, right where they are awaited. -/
theorem rtlGo_rtlsFrom (R : Shapes) : ∀ (l : List Nat) (i : Nat), rtlGo R i l.length (rtlsFrom i l) = true
  | [], _ => by simp [rtlsFrom, rtlGo]
  | r :: l, i => by simp only [rtlsFrom, List.length_cons, rtlGo, beq_self_eq_true, Bool.true_and]; exact rtlGo_rtlsFrom R l (i + 1)

/-- **A call with the `%rtl` ops of its callee's shape is a complete body.** -/
theorem callBody (P : Par) {b : Bell} {rin : Option Ring} {key : Option Noun} {subV : List Nat} {r0 : Nat}
    {rest : List Nat} {ret : Rets}
    (h : match key with | Option.none => P.R b = ret | some _ => ret = Rets.one)
    (hl : rest.length + 1 = ret.size) : bodyOK P (callOpR b rin key Option.none subV r0 :: rtls rest) := by
  unfold bodyOK rtls
  cases key with
  | some k =>
    have h' : ret = Rets.one := h
    subst h'
    have : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [Rets.size] at hl; omega)
    subst this
    cases k <;> simp [callOpR, rtlsFrom, rtlGo]
  | none =>
    have h' : P.R b = ret := h
    have hn : (P.R b).size - 1 = rest.length := by rw [h', ← hl]; omega
    cases rin <;> simp only [callOpR, rtlGo, hn] <;> exact rtlGo_rtlsFrom _ _ _

/-- The same for the entry of a soft call with a memo key, `%cam`. -/
theorem camBody (P : Par) {b : Bell} {k : Noun} {subV : List Nat} {r0 : Nat} {rest : List Nat} {ret : Rets}
    (h : ret = Rets.one) (hl : rest.length + 1 = ret.size) :
    bodyOK P (Pole.cam b subV r0 k :: rtls rest) := by
  subst h
  have : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [Rets.size] at hl; omega)
  subst this
  simp [bodyOK, rtls, rtlsFrom, rtlGo]

end Formalization.SkaModel.RW
