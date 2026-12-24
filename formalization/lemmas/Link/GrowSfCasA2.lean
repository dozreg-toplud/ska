import lemmas.Link.GrowSfK
import lemmas.Link.RunSMCall
import lemmas.Fin.FinEnvDef
import lemmas.Total.ShapeRun
import lemmas.Link.Mold.CodeTab
import lemmas.Link.Shape.Ev
import lemmas.Link.Drv.Callee
import lemmas.Link.CacheForm

/-!
# Support facts for the rest of the direct call of `%2` at mono `|` (track CAS A, 2026-12-24; page 12.4 (c))

A file of its own, so that the tables of `%3`, `%4`, `%5` (which import `GrowSfCasA.lean`) do not rebuild when it
changes.  What the entries `..$@Bn2d..` of `tools/linkgen/spec-casa.txt` use:

* `sndD_n2_code`: the callee of a direct call has an entry in the table of codes (from the premise `hsnd`).
* `sndD_made`: (SOUND-COD) at `(made p sup)`, the nomm that `+sound` is asked at (Hoon 4021).
* `made_nodeA`: the inlined `+made` of the trap's nomm computes `made p sup`; `madeRun`, `madeRun_intro`,
  `madeRun_eval`: its run under a name the loop's `simp` does not open (no split of `p` by constructor).
* `six_flag_same`: a test of the Nock on a flag with the same value in both branches (the drop test at the goals
  `%done` and `%pick`: no split of the callee's pure flag).
* `soundFar_this`, `alloc_this`: the cell key (the need is `this`: `sof` is `|`, `sub-v` is one register).
* `sofTestS_cases`: the ways of the Nock's test `sof` (Hoon 4020 to 4026: `?&` and `?|` stop at the first answer), each
  with the value of the model's `sofTestS`.  A crash of `+need-soft` is excluded by the callee's sock (`hless`), a
  crash of `+hinted` by (SOUND-COD) (`hinted_of_sndD`, track RUM).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec.Drv (sofTestS)

/-- The callee of a direct call has an entry in the table of codes. -/
theorem sndD_n2_code {cod : CodeTab} {p q : Nomm} {b : Bell} {key : Option Noun}
    (h : SndD cod.nomm 3 (Nomm.n2 p q (some (b, key)))) : ∃ e, Ana.Treap.get cod b = some e := by
  obtain ⟨m, hm, -⟩ := h.2 b (by simp [infoB])
  cases hx : Ana.Treap.get cod b with
  | none => simp [CodeTab.nomm, hx] at hm
  | some e => exact ⟨e, rfl⟩

/-- (SOUND-COD) at the nomm `(made p sup)`. -/
theorem sndD_made {cod : Bell → Option Nomm} {p : Nomm} {sup : Option Nomm} (hp : SndD cod 3 p)
    (hs : ∀ s, sup = some s → SndD cod 3 s) : SndD cod 3 (made p sup) := by
  unfold made
  split
  · exact hs _ rfl
  · exact hp

/-- **The ways of the Nock's test `sof`**, each with the value of the model's test. -/
theorem sofTestS_cases {cod : CodeTab} (sure : Bell → NeedOrd) {m p q : Nomm} {b : Bell} (ned : NeedOrd)
    (hm : SndD cod.nomm 3 m) (hp : SndD cod.nomm 3 p) (hq : SndD cod.nomm 3 q) (hl : b.less ≠ Sock.void) :
    (soundFar cod.nomm 3 m ned = some true ∧ sofTestS (sndOf cod.nomm) cod.pure sure m p q b ned = false) ∨
    (soundFar cod.nomm 3 m ned = some false ∧ needSoft ned (sure b) b.less = some true ∧
      sofTestS (sndOf cod.nomm) cod.pure sure m p q b ned = true) ∨
    (soundFar cod.nomm 3 m ned = some false ∧ needSoft ned (sure b) b.less = some false ∧
      hinted cod.pure p = some true ∧ sofTestS (sndOf cod.nomm) cod.pure sure m p q b ned = true) ∨
    (soundFar cod.nomm 3 m ned = some false ∧ needSoft ned (sure b) b.less = some false ∧
      hinted cod.pure p = some false ∧ hinted cod.pure q = some true ∧
      sofTestS (sndOf cod.nomm) cod.pure sure m p q b ned = true) ∨
    (soundFar cod.nomm 3 m ned = some false ∧ needSoft ned (sure b) b.less = some false ∧
      hinted cod.pure p = some false ∧ hinted cod.pure q = some false ∧
      sofTestS (sndOf cod.nomm) cod.pure sure m p q b ned = false) := by
  have hc : ∀ b m, cod.nomm b = some m → ∃ v, cod.pure b = some v := by
    intro b m h
    cases hx : Ana.Treap.get cod b with
    | none => simp [CodeTab.nomm, hx] at h
    | some e => exact ⟨e.2.1, by simp [CodeTab.pure, hx]⟩
  obtain ⟨s, hs⟩ := soundFar_some 3 m hm ned
  obtain ⟨n, hn⟩ := needSoft_some ned (sure b) b.less hl
  obtain ⟨x, hx⟩ := hinted_of_sndD hc hp
  obtain ⟨y, hy⟩ := hinted_of_sndD hc hq
  cases s <;> cases n <;> cases x <;> cases y <;> simp [sofTestS, sndOf, hs, hn, hx, hy, orB]

/-- The node of the trap's nomm that is `+made` (Hoon 5234), inlined at its one call (Hoon 4021): the text of
`madeN` of `lemmas/Link/Shape/RunShape.lean` (that module imports the table of `+run-shape`: no case table of the
trap of `+run` can import it). -/
abbrev madeNodeA : Nomm :=
  .n6 (.n6 (.n6 (.n3 (.n0 12)) (.n6 (.n5 (.n1 (A 0)) (.n0 24)) (.n5 (.n1 (A 1)) (.n0 25)) (.n1 (A 1))) (.n1 (A 1)))
    (.n6 (.n3 (.n0 13)) (.n1 (A 0)) (.n1 (A 1))) (.n1 (A 1))) (.n0 27) (.n0 12)

theorem made_of_neA {p : Nomm} (h : p ≠ .n0 1) (sup : Option Nomm) : made p sup = p := by
  unfold made; split
  · exact absurd rfl h
  · rfl

/-- **The inlined `+made` computes `made p sup`** at any nomm `p` (the proof of `made_node` of
`lemmas/Link/Shape/RunShape.lean`).  A simp lemma of the case scripts, with `↓`: it rewrites the node before the
loop's `simp` opens its tests on `p.toNoun`. -/
theorem made_nodeA (lib : Lib) (gul : Noun) (t : Trace) (a b : Noun) (p : Nomm) (sup : Option Nomm) :
    nommG lib gul t (C a (C (C p.toNoun (unitNoun Nomm.toNoun sup)) b)) madeNodeA =
      some (Tone.zero (made p sup).toNoun) := by
  by_cases hp : p = .n0 1
  · subst hp; cases sup <;> (simp only [made]; l2_ev)
  · rw [made_of_neA hp]
    cases p with
    | n0 ax =>
      have hx : ax ≠ 1 := fun e => hp (by rw [e])
      cases sup <;> l2_ev
    | n2 p q info => cases sup <;> l2_ev
    | _ => cases sup <;> l2_ev

/-- The run of the node of `+made` under a name that the loop's `simp` does not open (CAS C 2's cure): in the
trap's nomm the node stands in the continuation of a bind, `simp` simplifies that continuation before the value is
put in, so `made_nodeA` meets a variable as the subject and does not match, and the equations of `nommG` open the
tests on `p.toNoun`.  `madeRun_intro` (in `extra` with `↓`) folds the node at ANY subject; `madeRun_eval` (plain, in
`extra`) computes it once the subject is in. -/
noncomputable def madeRun (lib : Lib) (gul : Noun) (t : Trace) (s : Noun) : Option Tone := nommG lib gul t s madeNodeA

theorem madeRun_intro (lib : Lib) (gul : Noun) (t : Trace) (s : Noun) :
    nommG lib gul t s madeNodeA = madeRun lib gul t s := rfl

theorem madeRun_eval (lib : Lib) (gul : Noun) (t : Trace) (a b : Noun) (p : Nomm) (sup : Option Nomm) :
    madeRun lib gul t (C a (C (C p.toNoun (unitNoun Nomm.toNoun sup)) b)) =
      some (Tone.zero (made p sup).toNoun) := made_nodeA lib gul t a b p sup

/-- **A test of the Nock on a flag, both of whose branches are the same value, is that value** (the matcher is that
of `nommG`'s case `%6`).  The drop test of the direct call reads the callee's pure flag first
(`?: &(callee-pure ?=(%next -.goal) ..)`, Hoon 3985): at the goals `%done` and `%pick` both branches are `|`, and
without this lemma (in `extra`) the loop splits the flag and walks the rest of the call twice. -/
theorem six_flag_same (c : Prop) [Decidable c] (x : Option Tone) (z : Noun → Option Tone) :
    nommG.match_1 (fun _ => Option Tone) (if c then A 0 else A 1) (fun _ => x) (fun _ => x) z = x := by
  split <;> rfl

/-- **`+sound` at the need `this` says yes at every nomm** (`+sound-far`, Hoon 5190: a need that is not a pair is
sound).  At a CELL key the callee's need is `this` (Hoon 4003), so the Nock's test `sof` stops at its first test with
`|`, as the model's `sof` does (`RunLaws.sofThis`). -/
theorem soundFar_this (cod : Bell → Option Nomm) (m : Nomm) : soundFar cod 3 m NeedOrd.this = some true := by
  cases m <;> rfl

/-- **`+need-ord-alloc-regs` at `this` is one fresh register**: at a cell key `sub-v` is that one register, and
`%csm` takes its head (`-.sub-v`, Hoon 4034).  A loop step of the case scripts puts it in for the need the model
returned (`have hw := alloc_this (by assumption); subst hw`). -/
theorem alloc_this {Map : Type → Type} [HoonMap Map] {g g' : Gen Map} {w : Need}
    (h : needOrdAllocRegs NeedOrd.this g = some (w, g')) : w = Need.this g.re := by
  simp only [needOrdAllocRegs, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h
  exact h.1.symm

end Link
end Formalization

#print axioms Formalization.Link.sndD_n2_code
#print axioms Formalization.Link.sndD_made
#print axioms Formalization.Link.sofTestS_cases
#print axioms Formalization.Link.made_nodeA
#print axioms Formalization.Link.madeRun_eval
#print axioms Formalization.Link.six_flag_same
#print axioms Formalization.Link.soundFar_this
#print axioms Formalization.Link.alloc_this
