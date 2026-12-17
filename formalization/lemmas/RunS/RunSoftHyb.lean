import lemmas.RunS.RunSoftDone
import lemmas.RunS.SoftWalk

/-! # The hybrid step: one invariant of the open calls that one `softEmit` keeps

(Track RN1, twenty-eighth run, Fable 5.2, 2026-12-17.)

`AllOK need s`: `StOK s`, `CallOK` of every open call, and four clauses beside (`Extra`):

* (APART) `nodup`, `disj`, `lt`: the labels `head`, the block of the bond, `last`, `plain` and (kind 2) the
  epilogue of one open call are distinct, below `bo-gen`, and two open calls share none of them.  Executed:
  harness H50, rows `OwnNodup`, `OwnDisj`; `lt` is `StOK` for the first four and row `Epil2` for the epilogue.
* (REQ-LIVE) `reqLive`: for a call of kind 0 or 2 with a recorded request and an open call whose bond is reached
  from its `out`, no register of the need of a recorded request of the second is written by the first.  Row
  `ReqLive`.
* (TRIES-ANY-RE) `tries`: the clause `CallOK.tries` for the cuts made at any `re-gen` not below the state's.
  Rows `TriesShift*`.

`softEmit_wok`: the walk of `SoftWalk.lean` at a state and a call.  `allOK_hyb`: the step. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The invariant -/

/-- The epilogue of a deferred `%mean`. -/
def epiOf (e : SoftCall) : List Nat := match e.aux with
  | some a => if e.kin = 2 then [a.1] else []
  | Option.none => []

/-- The labels of an open call: its head, the block of its bond, `last`, `plain`, the epilogue. -/
def ownL (o : Nat) (e : SoftCall) : List Nat := [e.head, o, e.last, e.plain] ++ epiOf e

theorem mem_epiOf {e : SoftCall} {x : Nat} : x ∈ epiOf e ↔ e.kin = 2 ∧ ∃ body, e.aux = some (x, body) := by
  unfold epiOf
  cases ha : e.aux with
  | none => simp
  | some a =>
    obtain ⟨ep, body⟩ := a
    by_cases hk : e.kin = 2
    · simp only [if_pos hk, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hk, body, rfl⟩
      · rintro ⟨_, body', hb⟩; cases hb; rfl
    · simp only [if_neg hk]
      constructor
      · intro h; cases h
      · rintro ⟨h, _⟩; exact absurd h hk

/-- The clauses of the invariant beside `StOK` and `CallOK`. -/
structure Extra (s : GenSf TM) : Prop where
  nodup : ∀ o e, HoonMap.get s.soft o = some e → (ownL o e).Nodup
  disj : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
    ∀ x ∈ ownL o e, x ∉ ownL o' e'
  lt : ∀ o e, HoonMap.get s.soft o = some e → ∀ x ∈ ownL o e, x < s.g.bo
  reqLive : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≠ 1 → e.req ≠ [] →
    ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x e', Reach s e.out x → HoonMap.get s.soft x = some e' →
      ∀ q ∈ e'.req, ∀ r ∈ flattenNeed q.2.1, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r
  tries : ∀ o e, HoonMap.get s.soft o = some e → ∀ g0 : Gen TM, g0.cond = s.g.cond → s.g.re ≤ g0.re →
    ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
    softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 = some ((opsC, topsC), g1) →
    softTriesP topsC ≠ [] →
    (∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2) ∧
    coverAt ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true ∧
    (∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')

/-- **The invariant of the open calls.** -/
structure AllOK (need : Bell → Option NeedOrd) (s : GenSf TM) : Prop where
  ok : StOK s
  call : ∀ o e, HoonMap.get s.soft o = some e → CallOK need s o e
  ex : Extra s

/-! ## 2. The walk at a state and a call -/

/-- The registers that the new code of `head` and `last` names beside those of the old blocks: the sources and
the needs of the recorded requests, the callee's need. -/
def Breg (e : SoftCall) (r : Nat) : Prop :=
  (∃ q ∈ e.req, r = q.1 ∨ r ∈ flattenNeed q.2.1) ∨ r ∈ flattenNeed e.ned

/-- The parameters of the walk of `softEmit o e` from the state `s`. -/
def wparOf (s : GenSf TM) (e : SoftCall) : WPar where
  B0 := s.g.blocks
  bo0 := s.g.bo
  re0 := s.g.re
  cond0 := s.g.cond
  tags0 := s.g.tags
  Own := fun R => R = e.head ∨ R = e.last ∨ R = e.plain ∨ (e.req ≠ [] ∧ R ∈ epiOf e)
  OP := fun R t => ∃ b, HoonMap.get s.g.blocks R = some b ∧ t ∈ finTargets b.fin
  Old := fun R r => r < s.g.re ∧ ((∃ b, HoonMap.get s.g.blocks R = some b ∧ r ∈ useRegs b) ∨
    ((R = e.head ∨ R = e.last) ∧ Breg e r))

theorem own_mem {s : GenSf TM} {o : Nat} {e : SoftCall} {R : Nat} (h : (wparOf s e).Own R) : R ∈ ownL o e := by
  rcases h with rfl | rfl | rfl | ⟨_, h⟩
  · simp [ownL]
  · simp [ownL]
  · simp [ownL]
  · exact List.mem_append.2 (Or.inr h)

theorem own_ne {s : GenSf TM} {o : Nat} {e : SoftCall} (hnd : (ownL o e).Nodup) {R : Nat}
    (h : (wparOf s e).Own R) : R ≠ o := by
  intro h0
  subst h0
  rcases h with h | h | h | ⟨_, h⟩
  · simp [ownL, ← h] at hnd
  · simp [ownL, ← h] at hnd
  · simp [ownL, ← h] at hnd
  · simp [ownL, h] at hnd

theorem wparOf_ok {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) : (wparOf s e).OK := by
  refine ⟨fun R hR => hA.ex.lt o e he R (own_mem hR), fun R b _ hb t ht => ⟨(hA.ok.lab R b hb).2 t ht, b, hb, ht⟩,
    fun R r h => h.1, fun R b _ hb r hr => ⟨hA.ok.uses R b hb r hr, Or.inl ⟨b, hb, hr⟩⟩⟩

theorem softCallP_regs (e : SoftCall) (v : List Nat) (d : Nat) (r : Nat) (hr : r = d ∨ r ∈ v) :
    r ∈ Opt.poleRegs (softCallP e v d) := by
  unfold softCallP
  cases e.key with
  | some k => simpa [Opt.poleRegs] using hr
  | none => cases e.rin <;> simpa [callOpR, Opt.poleRegs] using hr

theorem emitHyp_of {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (hreq : e.req ≠ []) : EmitHyp (wparOf s e) e := by
  have hok := hA.ok
  have C := hA.call o e he
  have sh := hok.dom.shape o e he
  have hpl : ∀ r, e.kin = 0 → r = e.pro ∨ r ∈ flattenNeed e.ned → (wparOf s e).Old e.plain r := by
    intro r hk hr
    have K := C.k0 hk hreq
    refine ⟨?_, Or.inl ⟨_, K.plain, ?_⟩⟩
    · rcases hr with rfl | hr
      · exact (hok.soft.regs o e he).2 hk
      · exact (hok.soft.regs o e he).1 r hr
    · exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨_, List.mem_singleton.2 rfl, softCallP_regs e _ _ r hr⟩))
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    fun hk ep body ha => Or.inr (Or.inr (Or.inr ⟨hreq, mem_epiOf.2 ⟨hk, body, ha⟩⟩)),
    fun hk => hok.soft.out o e he hk, fun hk => ?_, ?_, fun q hq => ?_, fun q hq r hr => ?_, fun r hr => ?_,
    fun hk => hpl _ hk (Or.inl rfl)⟩
  · have h2 := C.kin
    by_cases hk0 : e.kin = 0
    · exact ⟨_, (C.k0 hk0 hreq).plain, by simp [finTargets, jmp0]⟩
    · obtain ⟨ep, body, K⟩ := C.k2 (by omega) hreq
      obtain ⟨pla, hp, hf⟩ := K.plain
      exact ⟨pla, hp, by rw [hf]; simp [finTargets, jmp0]⟩
  · obtain ⟨b, hb, _, hf⟩ := sh.last
    exact ⟨b, hb, by rw [hf]; simp [finTargets, jmp0]⟩
  · have h1 := (hok.soft.req o e he q hq).1
    exact ⟨⟨h1, Or.inr ⟨Or.inl rfl, Or.inl ⟨q, hq, Or.inl rfl⟩⟩⟩, ⟨h1, Or.inr ⟨Or.inr rfl, Or.inl ⟨q, hq, Or.inl rfl⟩⟩⟩⟩
  · have h1 := (hok.soft.req o e he q hq).2 r hr
    exact ⟨⟨h1, Or.inr ⟨Or.inl rfl, Or.inl ⟨q, hq, Or.inr hr⟩⟩⟩, ⟨h1, Or.inr ⟨Or.inr rfl, Or.inl ⟨q, hq, Or.inr hr⟩⟩⟩⟩
  · exact ⟨⟨(hok.soft.regs o e he).1 r hr, Or.inr ⟨Or.inr rfl, Or.inr hr⟩⟩, fun hk => hpl r hk (Or.inr hr)⟩

/-- **The walk of `softEmit o e` from a state of the invariant**: every label behind has an owner, the old
labels themselves, and every block is an old block or a block of an owner (`WOK`). -/
theorem softEmit_wok {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) :
    ∃ π : Nat → Nat, WOK (wparOf s e) π g' := by
  have hW0 : WOK (wparOf s e) id s.g :=
    ⟨Nat.le_refl _, Nat.le_refl _, hA.ok.nodrop, rfl, rfl, fun _ _ => rfl,
      fun x b hb => ⟨(hA.ok.lab x b hb).1, Or.inl hb⟩, fun x b hb => by
        rw [show HoonMap.get s.g.blocks x = some b from hb]; rfl⟩
  obtain ⟨π, _, _, _, hW, _⟩ := softEmit_wk (wparOf_ok hA he) o e (emitHyp_of hA he) id s.g () g' hW0
    (fun _ h => h.elim) hE
  exact ⟨π, hW⟩

/-! ## 3. The step: the setup and the blocks -/

/-- The setup of the step: a state of the invariant with no soft label, an open call, and the code behind its
`softEmit` with the owners of the walk. -/
structure HStep (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (e : SoftCall) (π : Nat → Nat)
    (g' : Gen TM) : Prop where
  all : AllOK need s
  he : HoonMap.get s.soft o = some e
  nl : ∀ l, HoonMap.get s.sofp l = none
  wok : WOK (wparOf s e) π g'

section step

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {e : SoftCall} {π : Nat → Nat} {g' : Gen TM}

theorem HStep.other (_H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall}
    (h2 : HoonMap.get (hyb s o g').soft o2 = some e2) : o2 ≠ o ∧ HoonMap.get s.soft o2 = some e2 := by
  rw [hyb_soft] at h2
  by_cases h : o2 = o
  · rw [if_pos h] at h2; cases h2
  · rw [if_neg h] at h2; exact ⟨h, h2⟩

theorem HStep.soft_none (_H : HStep need s o e π g') {x : Nat} (h : HoonMap.get s.soft x = none) :
    HoonMap.get (hyb s o g').soft x = none := by
  rw [hyb_soft]
  split
  · rfl
  · exact h

/-- A label of an open call other than the one closed is no owner. -/
theorem HStep.notOwn (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) {x : Nat} (hx : x ∈ ownL o2 e2) : ¬ (wparOf s e).Own x :=
  fun hO => H.all.ex.disj o2 e2 o e h2 H.he hne x hx (own_mem hO)

/-- A block behind at a label below the old `bo-gen` that is no owner is the old block. -/
theorem HStep.blk_old (H : HStep need s o e π g') {x : Nat} {b : Blob} (hb : HoonMap.get g'.blocks x = some b)
    (hx : ¬ (wparOf s e).Own x) (hlt : x < s.g.bo) : HoonMap.get s.g.blocks x = some b := by
  rcases (H.wok.blk x b hb).2 with h | h
  · exact h
  · have := h.own
    rw [H.wok.idp x hlt] at this
    exact absurd this hx

/-- An old block at a label that is no owner is still there. -/
theorem HStep.keep_old (H : HStep need s o e π g') {x : Nat} {b : Blob} (hb : HoonMap.get s.g.blocks x = some b)
    (hx : ¬ (wparOf s e).Own x) : HoonMap.get g'.blocks x = some b := by
  have h := H.wok.keep x b hb
  cases h' : HoonMap.get g'.blocks x with
  | none => rw [h'] at h; cases h
  | some b' =>
    have := H.blk_old h' hx (H.all.ok.lab x b hb).1
    rw [hb] at this
    cases this
    rfl

theorem HStep.fd (H : HStep need s o e π g') {e2 : SoftCall} {B : List Pole} {r : Nat} (h : FailD s e2 B r) :
    FailD (hyb s o g') e2 B r := ⟨Nat.lt_of_lt_of_le h.1 H.wok.re, h.2⟩

theorem unp_blk {g : Gen TM} {x : Nat} {bU : Blob} (h : HoonMap.get (unpM g) x = some bU) :
    ∃ b, HoonMap.get g.blocks x = some b ∧ bU = renBlob (unproxy g.cond) b := by
  rw [get_unpM] at h
  cases hb : HoonMap.get g.blocks x with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨b, rfl, rfl⟩

theorem jmp_tgt (u : Nat → Nat) (b : Blob) {j : Jmp} (hj : j ∈ Opt.getJmps (renBlob u b).fin) :
    j.there ∈ finTargets b.fin := by
  rw [← finTargets_renFin u b.fin, finTargets_getJmps]
  exact List.mem_map.2 ⟨j, hj, rfl⟩

theorem tgt_jmp (u : Nat → Nat) (b : Blob) {t : Nat} (ht : t ∈ finTargets b.fin) :
    ∃ j ∈ Opt.getJmps (renBlob u b).fin, j.there = t := by
  rw [← finTargets_renFin u b.fin, finTargets_getJmps] at ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  exact ⟨j, hj, rfl⟩

theorem Reach.tgt {s : GenSf TM} {a R t : Nat} {b0 : Blob} (h : Reach s a R)
    (hb : HoonMap.get s.g.blocks R = some b0) (ht : t ∈ finTargets b0.fin) : Reach s a t := by
  obtain ⟨j, hj, rfl⟩ := tgt_jmp (unproxy s.g.cond) b0 ht
  exact Reach.jmp (b := renBlob (unproxy s.g.cond) b0) h (by rw [get_unpM, hb]; rfl) hj

/-- A block reached from an old block in the code behind has an owner that the old code reaches. -/
theorem HStep.reach (H : HStep need s o e π g') {a x : Nat} (ha : a < s.g.bo) (h : Reach (hyb s o g') a x) :
    Reach s a (π x) := by
  induction h with
  | refl => rw [H.wok.idp a ha]; exact Reach.refl
  | @jmp x bU j _ hb hj ih =>
    have hb : HoonMap.get (unpM g') x = some bU := hb
    obtain ⟨b, hb', rfl⟩ := unp_blk hb
    have ht := jmp_tgt _ b hj
    rcases (show HoonMap.get s.g.blocks x = some b ∨ _ from (H.wok.blk x b hb').2) with h0 | hC
    · have hl := H.all.ok.lab x b h0
      rw [H.wok.idp x hl.1] at ih
      rw [H.wok.idp _ (hl.2 _ ht)]
      exact ih.tgt h0 ht
    · rcases (hC.tgt _ ht).2 with ⟨_, e1, _⟩ | ⟨b0, hb0, ht0⟩
      · rw [e1]; exact ih
      · exact ih.tgt hb0 ht0
  | @soft x c _ hc hk ih =>
    obtain ⟨_, hc'⟩ := H.other hc
    rw [H.wok.idp x (H.all.ok.key_lt hc')] at ih
    rw [H.wok.idp _ (H.all.ok.soft.out x c hc' hk)]
    exact Reach.soft ih hc' hk

/-- The same for the paths that do not pass the block of the bond of another open call. -/
theorem HStep.before (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} {T x : Nat} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) (hT : T < s.g.bo) (h : Before (hyb s o g') o2 T x) :
    Before s o2 T (π x) := by
  induction h with
  | refl => rw [H.wok.idp T hT]; exact Before.refl
  | @jmp x bU j hx hb hj _ ih =>
    have hb : HoonMap.get (unpM g') x = some bU := hb
    obtain ⟨b, hb', rfl⟩ := unp_blk hb
    have ht := jmp_tgt _ b hj
    rcases (show HoonMap.get s.g.blocks x = some b ∨ _ from (H.wok.blk x b hb').2) with h0 | hC
    · have hl := H.all.ok.lab x b h0
      rw [H.wok.idp _ (hl.2 _ ht)] at ih
      rw [H.wok.idp x hl.1]
      obtain ⟨j', hj', e'⟩ := tgt_jmp (unproxy s.g.cond) b ht
      exact Before.jmp (b := renBlob (unproxy s.g.cond) b) hx (by rw [get_unpM, h0]; rfl) hj'
        (by rw [e']; exact ih)
    · rcases (hC.tgt _ ht).2 with ⟨_, e1, _⟩ | ⟨b0, hb0, ht0⟩
      · rw [← e1]; exact ih
      · obtain ⟨j', hj', e'⟩ := tgt_jmp (unproxy s.g.cond) b0 ht0
        exact Before.jmp (b := renBlob (unproxy s.g.cond) b0)
          (fun h => H.notOwn hne h2 (by simp [ownL]) (show (wparOf s e).Own o2 from h ▸ hC.own))
          (by rw [get_unpM, hb0]; rfl) hj' (by rw [e']; exact ih)
  | @soft x c hx hc hk _ ih =>
    obtain ⟨_, hc'⟩ := H.other hc
    rw [H.wok.idp _ (H.all.ok.soft.out x c hc' hk)] at ih
    rw [H.wok.idp x (H.all.ok.key_lt hc')]
    exact Before.soft hx hc' hk ih

/-- A label below the old `bo-gen` with one predecessor in the old code, no owner, has that one predecessor in
the code behind. -/
theorem HStep.predOld (H : HStep need s o e π g') {T y : Nat} (hT : T < s.g.bo) (hy : ¬ (wparOf s e).Own y)
    (hs : ∀ x b, HoonMap.get (unpM s.g) x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = T → x = y) :
    ∀ x b, HoonMap.get (unpM g') x = some b → ∀ j ∈ Opt.getJmps b.fin, j.there = T → x = y := by
  intro x bU hb j hj hjT
  obtain ⟨b, hb', rfl⟩ := unp_blk hb
  have ht := jmp_tgt _ b hj
  rw [hjT] at ht
  rcases (show HoonMap.get s.g.blocks x = some b ∨ _ from (H.wok.blk x b hb').2) with h0 | hC
  · obtain ⟨j', hj', e'⟩ := tgt_jmp (unproxy s.g.cond) b ht
    exact hs x (renBlob (unproxy s.g.cond) b) (by rw [get_unpM, h0]; rfl) j' hj' e'
  · rcases (hC.tgt _ ht).2 with ⟨h1, _⟩ | ⟨b0, hb0, ht0⟩
    · exact absurd hT (Nat.not_lt.2 h1)
    · rw [H.wok.idp T hT] at ht0
      obtain ⟨j', hj', e'⟩ := tgt_jmp (unproxy s.g.cond) b0 ht0
      have := hs (π x) (renBlob (unproxy s.g.cond) b0) (by rw [get_unpM, hb0]; rfl) j' hj' e'
      exact absurd (show (wparOf s e).Own y from this ▸ hC.own) hy

/-- The code that reaches `last` of an open call from another label passes the block of its bond. -/
theorem reach_last {s : GenSf TM} {o : Nat} {e : SoftCall} (C : CallOK need s o e) {a : Nat}
    (h : Reach s a e.last) (ha : a ≠ e.last) : Reach s a o := by
  generalize hx : e.last = x at h
  cases h with
  | refl => exact absurd hx.symm ha
  | @jmp x' b j h1 hb hj =>
    have := C.lastPred x' b hb j hj hx.symm
    rw [this] at h1
    exact h1
  | @soft x' c h1 hc hk => exact absurd hx.symm (C.outL x' c hc hk)

theorem defs_all {b : Blob} {r : Nat} (h : r ∈ b.par ++ Opt.blockDefs b) : r ∈ allRegs b := by
  unfold allRegs useRegs
  rcases List.mem_append.1 h with h | h
  · exact List.mem_append.2 (Or.inl h)
  · unfold Opt.blockDefs at h
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append.2 (Or.inl h)
    · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 h
      exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨p, hp, aliasDst_mem hd⟩))))

theorem rank_lt {a b B u v : Nat} (h : a < b) (hu : u ≤ B) : a * (B + 1) + u < b * (B + 1) + v := by
  have h1 : (a + 1) * (B + 1) ≤ b * (B + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at h1
  generalize a * (B + 1) = A at *
  generalize b * (B + 1) = C at *
  omega

/-! ## 4. The step: the registers of the blocks behind an open call -/

/-- A register made by the step is not written by the block of the bond of an open call, and no recorded need
of the call names it. -/
theorem HStep.fd_fresh (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} {bO : Blob} {r : Nat}
    (h2 : HoonMap.get s.soft o2 = some e2) (hb : HoonMap.get s.g.blocks o2 = some bO) (h1 : s.g.re ≤ r)
    (h3 : r < g'.re) : FailD (hyb s o g') e2 (bO.body.map (renPole (unproxy s.g.cond))) r := by
  refine ⟨h3, fun q hq hr => ?_, fun hr => ?_⟩
  · have := (H.all.ok.soft.req o2 e2 h2 q hq).2 r hr
    omega
  · obtain ⟨p', hp', hd⟩ := List.mem_filterMap.1 hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    have h4 := aliasDst_mem hd
    rw [poleRegs_renPole] at h4
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 h4
    have h5 := H.all.ok.uses o2 bO hb r0 (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨p, hp, hr0⟩)))
    have := unproxy_lt' H.all.ok h5
    omega

/-- **(LIVE) behind the step** of an open call that is not the one closed: the registers of a block that the
code behind reaches from `out` are registers of the old block at its owner, registers that the block of the bond
of the closed call reads (the hooks, (REQ-LIVE)), or fresh.  `X`: the labels left out (the epilogue). -/
theorem HStep.live (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} {bO : Blob} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) (hk : e2.kin ≠ 1) (hr2 : e2.req ≠ [])
    (hbO : HoonMap.get s.g.blocks o2 = some bO) (X : Nat → Prop) (hX : ∀ x, X x → x ∈ ownL o2 e2)
    (live : ∀ x b, Reach s e2.out x → ¬ X x → HoonMap.get (unpM s.g) x = some b →
      (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        ∀ r ∈ Opt.finRegs b.fin, FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) r)
    (hooks : ∀ x e', Reach s e2.out x → HoonMap.get s.soft x = some e' →
      (∀ q ∈ e'.req, FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond q.1)) ∧
      (∀ r ∈ flattenNeed e'.ned, FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
      (e'.kin = 0 → FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) e'.pro)) :
    ∀ x b, Reach (hyb s o g') e2.out x → ¬ X x → HoonMap.get (unpM g') x = some b →
      (∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, FailD (hyb s o g') e2 (bO.body.map (renPole (unproxy s.g.cond))) r) ∧
        ∀ r ∈ Opt.finRegs b.fin, FailD (hyb s o g') e2 (bO.body.map (renPole (unproxy s.g.cond))) r := by
  intro x bU hR hXx hb
  have hok := H.all.ok
  have hc : g'.cond = s.g.cond := H.wok.cond
  obtain ⟨b, hb', hbU⟩ := unp_blk hb
  rw [hc] at hbU
  subst hbU
  have hRs := H.reach (hok.soft.out o2 e2 h2 hk) hR
  have use : ∀ R b0, Reach s e2.out R → ¬ X R → HoonMap.get s.g.blocks R = some b0 → ∀ r ∈ useRegs b0,
      FailD s e2 (bO.body.map (renPole (unproxy s.g.cond))) (unproxy s.g.cond r) := by
    intro R b0 hRR hXR hb0 r hr
    have L := live R (renBlob (unproxy s.g.cond) b0) hRR hXR (by rw [get_unpM, hb0]; rfl)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
      exact L.1 (renPole (unproxy s.g.cond) p) (List.mem_map_of_mem hp) _
        (by rw [poleRegs_renPole]; exact List.mem_map_of_mem hr)
    · exact L.2 _ (by
        show _ ∈ Opt.finRegs (renFin (unproxy s.g.cond) b0.fin)
        rw [finRegs_renFin]; exact List.mem_map_of_mem hr)
  have K : ∀ r ∈ useRegs b, FailD (hyb s o g') e2 (bO.body.map (renPole (unproxy s.g.cond)))
      (unproxy s.g.cond r) := by
    intro r hr
    rcases (show HoonMap.get s.g.blocks x = some b ∨ _ from (H.wok.blk x b hb').2) with h0 | hC
    · rw [H.wok.idp x (hok.lab x b h0).1] at hRs
      exact H.fd (use x b hRs hXx h0 r hr)
    · obtain ⟨hlt, hOld | hfresh⟩ := hC.regs r (List.mem_append.2 (Or.inr hr))
      · obtain ⟨_, ⟨b0, hb0, hr0⟩ | ⟨hRhl, hB⟩⟩ := hOld
        · exact H.fd (use (π x) b0 hRs (fun h => H.notOwn hne h2 (hX _ h) hC.own) hb0 r hr0)
        · have sh := hok.dom.shape o e H.he
          have C := H.all.call o e H.he
          have hRo : Reach s e2.out o := by
            rcases hRhl with e1 | e1
            · rw [e1] at hRs
              obtain ⟨bH, hbH, _, hfH⟩ := sh.head
              exact hRs.tgt hbH (by rw [hfH]; simp [finTargets, jmp0])
            · rw [e1] at hRs
              exact reach_last C hRs (C.outL o2 e2 h2 hk)
          have Hk := hooks o e hRo H.he
          have RL := H.all.ex.reqLive o2 e2 h2 hk hr2 bO hbO o e hRo H.he
          rcases hB with ⟨q, hq, rfl | hrq⟩ | hned
          · exact H.fd (Hk.1 q hq)
          · rw [unproxy_fix (C.req.nprox q hq r hrq)]
            exact H.fd (RL q hq r hrq)
          · rw [unproxy_fix (sh.nprox r hned)]
            exact H.fd (Hk.2.1 r hned)
      · have hfresh : s.g.re ≤ r := hfresh
        rw [unproxy_ge hok hfresh]
        exact H.fd_fresh h2 hbO hfresh hlt
  refine ⟨fun p' hp' r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    rw [poleRegs_renPole] at hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact K r (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨p, hp, hr⟩)))
  · have hr' : r' ∈ Opt.finRegs (renFin (unproxy s.g.cond) b.fin) := hr'
    rw [finRegs_renFin] at hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact K r (List.mem_append.2 (Or.inr hr))

/-- The hooks behind the step of an open call that is not the one closed. -/
theorem HStep.hooks (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} {B : List Pole}
    (h2 : HoonMap.get s.soft o2 = some e2) (hk : e2.kin ≠ 1)
    (hooks : ∀ x e', Reach s e2.out x → HoonMap.get s.soft x = some e' →
      (∀ q ∈ e'.req, FailD s e2 B (unproxy s.g.cond q.1)) ∧
      (∀ r ∈ flattenNeed e'.ned, FailD s e2 B r) ∧ (e'.kin = 0 → FailD s e2 B e'.pro)) :
    ∀ x e', Reach (hyb s o g') e2.out x → HoonMap.get (hyb s o g').soft x = some e' →
      (∀ q ∈ e'.req, FailD (hyb s o g') e2 B (unproxy s.g.cond q.1)) ∧
      (∀ r ∈ flattenNeed e'.ned, FailD (hyb s o g') e2 B r) ∧ (e'.kin = 0 → FailD (hyb s o g') e2 B e'.pro) := by
  intro x e' hR he'
  obtain ⟨_, he's⟩ := H.other he'
  have hRs := H.reach (H.all.ok.soft.out o2 e2 h2 hk) hR
  rw [H.wok.idp x (H.all.ok.key_lt he's)] at hRs
  have Hk := hooks x e' hRs he's
  exact ⟨fun q hq => H.fd (Hk.1 q hq), fun r hr => H.fd (Hk.2.1 r hr), fun h => H.fd (Hk.2.2 h)⟩

theorem HStep.aftN (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall}
    (h2 : HoonMap.get s.soft o2 = some e2) (hk : e2.kin ≠ 1)
    (aft : ∀ x, Reach s e2.out x → x ≠ e2.head ∧ x ≠ e2.last ∧ x ≠ e2.plain ∧ x ≠ o2) :
    ∀ x, Reach (hyb s o g') e2.out x → x ≠ e2.head ∧ x ≠ e2.last ∧ x ≠ e2.plain ∧ x ≠ o2 := by
  intro x hR
  have hRs := H.reach (H.all.ok.soft.out o2 e2 h2 hk) hR
  by_cases hx : x < s.g.bo
  · rw [H.wok.idp x hx] at hRs
    exact aft x hRs
  · have L := H.all.ex.lt o2 e2 h2
    exact ⟨fun h => hx (by rw [h]; exact L _ (by simp [ownL])), fun h => hx (by rw [h]; exact L _ (by simp [ownL])),
      fun h => hx (by rw [h]; exact L _ (by simp [ownL])), fun h => hx (by rw [h]; exact L _ (by simp [ownL]))⟩

theorem HStep.k0 (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) (K : K0OK s o2 e2) (hk0 : e2.kin = 0) (hr2 : e2.req ≠ []) :
    K0OK (hyb s o g') o2 e2 := by
  have hc : (hyb s o g').g.cond = s.g.cond := H.wok.cond
  have hk : e2.kin ≠ 1 := by rw [hk0]; decide
  have hbO : ∀ bO, HoonMap.get (hyb s o g').g.blocks o2 = some bO → HoonMap.get s.g.blocks o2 = some bO :=
    fun bO h => H.blk_old h (H.notOwn hne h2 (by simp [ownL])) (H.all.ok.key_lt h2)
  refine ⟨H.keep_old K.plain (H.notOwn hne h2 (by simp [ownL])), by rw [hc]; exact K.proNP,
    H.soft_none K.plainNB, H.aftN h2 hk K.aftN, ?_, ?_⟩
  · intro bO hb x b hR hx
    rw [hc]
    exact H.live hne h2 hk hr2 (hbO bO hb) (fun _ => False) (fun _ h => h.elim)
      (fun x b hR _ hx => K.live bO (hbO bO hb) x b hR hx) (K.hooks bO (hbO bO hb)) x b hR id hx
  · intro bO hb
    rw [hc]
    exact H.hooks h2 hk (K.hooks bO (hbO bO hb))

theorem HStep.k2 (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} {ep : Nat} {body : Noun} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) (K : K2OK s o2 e2 ep body) (hk2 : e2.kin = 2) (hr2 : e2.req ≠ []) :
    K2OK (hyb s o g') o2 e2 ep body := by
  have hc : (hyb s o g').g.cond = s.g.cond := H.wok.cond
  have hk : e2.kin ≠ 1 := by rw [hk2]; decide
  have hno : ∀ {x}, x ∈ ownL o2 e2 → ¬ (wparOf s e).Own x := H.notOwn hne h2
  have hep : ep ∈ ownL o2 e2 := List.mem_append.2 (Or.inr (mem_epiOf.2 ⟨hk2, body, K.aux⟩))
  have hbO : ∀ bO, HoonMap.get (hyb s o g').g.blocks o2 = some bO → HoonMap.get s.g.blocks o2 = some bO :=
    fun bO h => H.blk_old h (hno (by simp [ownL])) (H.all.ok.key_lt h2)
  obtain ⟨pla, hp, hf⟩ := K.plain
  obtain ⟨epi, hE, hshape, hfin⟩ := K.epi
  refine ⟨K.aux, ⟨pla, H.keep_old hp (hno (by simp [ownL])), hf⟩, ⟨epi, H.keep_old hE (hno hep), hshape, ?_⟩,
    K.epiN, H.soft_none K.epiNB, H.soft_none K.plainNB,
    H.predOld (H.all.ex.lt o2 e2 h2 _ (by simp [ownL])) (hno (by simp [ownL])) K.plainPred,
    fun o' e' h => K.outP o' e' (H.other h).2, H.aftN h2 hk K.aftN, ?_, ?_⟩
  · intro bO hb y hy
    rw [hc] at hy ⊢
    exact H.fd (hfin bO (hbO bO hb) y hy)
  · intro bO hb x b hR hx hxb
    rw [hc]
    exact H.live hne h2 hk hr2 (hbO bO hb) (fun x => x = ep) (fun x h => by rw [h]; exact hep)
      (K.live bO (hbO bO hb)) (K.hooks bO (hbO bO hb)) x b hR hx hxb
  · intro bO hb
    rw [hc]
    exact H.hooks h2 hk (K.hooks bO (hbO bO hb))

/-- **`CallOK` behind the step** of an open call that is not the one closed. -/
theorem HStep.call (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) : CallOK need (hyb s o g') o2 e2 := by
  have C := H.all.call o2 e2 h2
  have hc : (hyb s o g').g.cond = s.g.cond := H.wok.cond
  have hno : ∀ {x}, x ∈ ownL o2 e2 → ¬ (wparOf s e).Own x := H.notOwn hne h2
  have hbO : ∀ bO, HoonMap.get (hyb s o g').g.blocks o2 = some bO → HoonMap.get s.g.blocks o2 = some bO :=
    fun bO h => H.blk_old h (hno (by simp [ownL])) (H.all.ok.key_lt h2)
  refine ⟨⟨by rw [hc]; exact C.req.nprox, by rw [hc]; exact C.req.src, C.req.nodup⟩, C.kin, C.env,
    H.predOld (H.all.ok.last_lt h2) (hno (by simp [ownL])) C.lastPred, by rw [hc]; exact C.nedNP,
    fun o' e' h => C.outL o' e' (H.other h).2, ?_, ?_, fun hk hr => H.k0 hne h2 (C.k0 hk hr) hk hr, ?_⟩
  · intro hr bO hb
    rw [hc]
    exact C.bond hr bO (hbO bO hb)
  · intro axs opsC topsC g1 hax hcut hne'
    obtain ⟨t1, t2, t3⟩ := H.all.ex.tries o2 e2 h2 g' H.wok.cond H.wok.re axs opsC topsC g1 hax hcut hne'
    exact ⟨fun bO hb => t1 bO (hbO bO hb), t2, t3⟩
  · intro hk hr
    obtain ⟨ep, body, K⟩ := C.k2 hk hr
    exact ⟨ep, body, H.k2 hne h2 K hk hr⟩

end step

end Formalization.SkaModel.RunSpec
