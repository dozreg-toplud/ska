import lemmas.RunS.RunSoftDone
import lemmas.RunS.SoftWalk
import lemmas.Run.Model.Ska.Member

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The hybrid step: one invariant of the open calls that one `softEmit` keeps

(Track RN1, twenty-eighth run, Fable 5.2, 2026-12-17.)

`AllOK need s`: `StOK s`, `CallOK` of every open call, and four clauses beside (`Extra`):

* (APART) `nodup`, `disj`, `lt`: the labels `head`, the block of the bond, `last`, `plain` and (kind 2) the
  epilogue of one open call are distinct, below `bo-gen`, and two open calls share none of them.  Executed:
  harness H50, rows `OwnNodup`, `OwnDisj`; `lt` is `StOK` for the first four and row `Epil2` for the epilogue.
* (REQ-LIVE) `reqLive`: for a call of kind 0 or 2 with a recorded request and an open call whose bond is reached
  from its `out`, no register of the need of a recorded request of the second is written by the first.  Row
  `ReqLive`.
* (TRIES-ANY-RE) `tries`: the clause `CallOK.tries` for the cuts made at any `re-gen` not below the state's and
  any `cond.gen` that agrees with the state's below the state's `re-gen` (since the twenty-ninth run: a record
  of `softRecord` makes a proxy above the old `re-gen`; the cuts read `cond.gen` at the sources of the recorded
  requests only, `softCutsM_cond` of `RunSoftAsk.lean`, so the clause follows from its form with the state's own
  `cond.gen`, `Extra.tries_of_eq` there).  Rows `TriesShift*`.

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

/-- (REQ-LIVE) of one open call `e` at `o`: every register of the need of a recorded request of an open call
whose bond is reached from `e.out` is in `FailD` of `e`. -/
def ReqLiveAt (s : GenSf TM) (o : Nat) (e : SoftCall) : Prop :=
  e.kin ≠ 1 → e.req ≠ [] →
    ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ x e', Reach s e.out x → HoonMap.get s.soft x = some e' →
      ∀ q ∈ e'.req, ∀ r ∈ flattenNeed q.2.1, FailD s e (bO.body.map (renPole (unproxy s.g.cond))) r

/-- (TRIES-ANY-RE) of one open call `e` at `o`: the clause `CallOK.tries` for the cuts made at any `g0` whose
`re-gen` is not below the state's and whose `cond.gen` agrees with the state's below the state's `re-gen`. -/
def TriesAt (s : GenSf TM) (o : Nat) (e : SoftCall) : Prop :=
  ∀ g0 : Gen TM, (∀ k, k < s.g.re → HoonMap.get g0.cond k = HoonMap.get s.g.cond k) → s.g.re ≤ g0.re →
    ∀ axs opsC topsC g1, softAxes e.ned 1 [] = some axs →
    softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 = some ((opsC, topsC), g1) →
    softTriesP topsC ≠ [] →
    (∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p, ∀ t ∈ softTriesP topsC, x ∉ flattenNeed t.2.2) ∧
    coverAtS ((topsC.map fun t => (t.1, t.2.2)).reverse)
      ((softTriesP topsC).map fun (_, _, n) => flattenNeed n).flatten e.ned 1 = true ∧
    (∀ t ∈ topsC, ∀ t' ∈ topsC, under t.1 t'.1 → t = t')

/-- The clauses of the invariant beside `StOK` and `CallOK`. -/
structure Extra (s : GenSf TM) : Prop where
  nodup : ∀ o e, HoonMap.get s.soft o = some e → (ownL o e).Nodup
  disj : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
    ∀ x ∈ ownL o e, x ∉ ownL o' e'
  lt : ∀ o e, HoonMap.get s.soft o = some e → ∀ x ∈ ownL o e, x < s.g.bo
  reqLive : ∀ o e, HoonMap.get s.soft o = some e → ReqLiveAt s o e
  tries : ∀ o e, HoonMap.get s.soft o = some e → TriesAt s o e
  /-- (NED-PAR), since the forty-first run (2026-12-23): no register of the callee's need of an open call is a
  parameter of a block.  At the state behind `+run` it is (FAM-PAR) (`Home.par`); `+coerce-lazy` gives no block
  a parameter; a parameter of a block that `+soft-emit` of ANOTHER call makes is a fresh register or a register
  of the need of a recorded request of that call (`Chg.pars`), and `nedOth` keeps those apart. -/
  par : ∀ o e, HoonMap.get s.soft o = some e → ∀ r ∈ flattenNeed e.ned, ∀ z bz,
    HoonMap.get s.g.blocks z = some bz → r ∉ bz.par
  /-- (NED-REQ): no register of the need of a recorded request of an open call is a register of the callee's
  need of another open call. -/
  nedOth : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
    ∀ q ∈ e'.req, ∀ r ∈ flattenNeed q.2.1, r ∉ flattenNeed e.ned

/-- **The invariant of the open calls.** -/
structure AllOK (need : Bell → Option NeedOrd) (s : GenSf TM) : Prop where
  ok : StOK s
  call : ∀ o e, HoonMap.get s.soft o = some e → CallOK need s o e
  ex : Extra s

/-- **The static part of the invariant**: what `+soft-emit` needs to leave a state of `StOK`.  No clause speaks
of the body of the block of a bond: the kind of an open call is at most 2; `plain` of a call with a recorded
request is the block of the call (kind 0) or a block that hops to `out` (kind 2); two open calls share none of
their labels; the labels are below `bo-gen`. -/
structure SOK (s : GenSf TM) : Prop where
  ok : StOK s
  kin : ∀ o e, HoonMap.get s.soft o = some e → e.kin ≤ 2
  plain0 : ∀ o e, HoonMap.get s.soft o = some e → e.kin = 0 → e.req ≠ [] → HoonMap.get s.g.blocks e.plain =
    some ⟨[], [softCallP e (flattenNeed e.ned) e.pro], Termin.hop (jmp0 e.out)⟩
  plain2 : ∀ o e, HoonMap.get s.soft o = some e → e.kin = 2 → e.req ≠ [] →
    ∃ pla, HoonMap.get s.g.blocks e.plain = some pla ∧ pla.fin = Termin.hop (jmp0 e.out)
  disj : ∀ o e o' e', HoonMap.get s.soft o = some e → HoonMap.get s.soft o' = some e' → o ≠ o' →
    ∀ x ∈ ownL o e, x ∉ ownL o' e'
  lt : ∀ o e, HoonMap.get s.soft o = some e → ∀ x ∈ ownL o e, x < s.g.bo

theorem AllOK.sok {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s) : SOK s :=
  ⟨hA.ok, fun o e h => (hA.call o e h).kin, fun o e h hk hr => ((hA.call o e h).k0 hk hr).plain,
    fun o e h hk hr => by
      obtain ⟨ep, body, K⟩ := (hA.call o e h).k2 hk hr
      exact K.plain,
    hA.ex.disj, hA.ex.lt⟩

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
  Par := fun r => ∃ q ∈ e.req, r ∈ flattenNeed q.2.1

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

theorem wparOf_ok {s : GenSf TM} (hA : SOK s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) : (wparOf s e).OK := by
  refine ⟨fun R hR => hA.lt o e he R (own_mem hR), fun R b _ hb t ht => ⟨(hA.ok.lab R b hb).2 t ht, b, hb, ht⟩,
    fun R r h => h.1, fun R b _ hb r hr => ⟨hA.ok.uses R b hb r hr, Or.inl ⟨b, hb, hr⟩⟩, fun R r h => ?_⟩
  rcases h.2 with ⟨b, hb, _⟩ | ⟨hR, _⟩
  · exact (hA.ok.lab R b hb).1
  · rcases hR with rfl | rfl
    · exact hA.lt o e he _ (by simp [ownL])
    · exact hA.lt o e he _ (by simp [ownL])

theorem softCallP_regs (e : SoftCall) (v : List Nat) (d : Nat) (r : Nat) (hr : r = d ∨ r ∈ v) :
    r ∈ Opt.poleRegs (softCallP e v d) := by
  unfold softCallP
  cases e.key with
  | some k => simpa [Opt.poleRegs] using hr
  | none => cases e.rin <;> simpa [callOpR, Opt.poleRegs] using hr

theorem emitHyp_of {s : GenSf TM} (hA : SOK s) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s.soft o = some e) (hreq : e.req ≠ []) : EmitHyp (wparOf s e) e := by
  have hok := hA.ok
  have sh := hok.dom.shape o e he
  have hpl : ∀ r, e.kin = 0 → r = e.pro ∨ r ∈ flattenNeed e.ned → (wparOf s e).Old e.plain r := by
    intro r hk hr
    refine ⟨?_, Or.inl ⟨_, hA.plain0 o e he hk hreq, ?_⟩⟩
    · rcases hr with rfl | hr
      · exact (hok.soft.regs o e he).2 hk
      · exact (hok.soft.regs o e he).1 r hr
    · exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨_, List.mem_singleton.2 rfl, softCallP_regs e _ _ r hr⟩))
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    fun hk ep body ha => Or.inr (Or.inr (Or.inr ⟨hreq, mem_epiOf.2 ⟨hk, body, ha⟩⟩)),
    fun hk => hok.soft.out o e he hk, fun hk => ?_, ?_, fun q hq => ?_, fun q hq r hr => ?_, fun r hr => ?_,
    fun hk => hpl _ hk (Or.inl rfl), fun q hq r hr => ⟨q, hq, hr⟩⟩
  · have h2 := hA.kin o e he
    by_cases hk0 : e.kin = 0
    · exact ⟨_, hA.plain0 o e he hk0 hreq, by simp [finTargets, jmp0]⟩
    · obtain ⟨pla, hp, hf⟩ := hA.plain2 o e he (by omega) hreq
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
theorem softEmit_wok {s : GenSf TM} (hA : SOK s) {o : Nat} {e : SoftCall}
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
structure SStep (s : GenSf TM) (o : Nat) (e : SoftCall) (π : Nat → Nat) (g' : Gen TM) : Prop where
  sok : SOK s
  he : HoonMap.get s.soft o = some e
  nl : ∀ l, HoonMap.get s.sofp l = none
  wok : WOK (wparOf s e) π g'

structure HStep (need : Bell → Option NeedOrd) (s : GenSf TM) (o : Nat) (e : SoftCall) (π : Nat → Nat)
    (g' : Gen TM) : Prop where
  all : AllOK need s
  he : HoonMap.get s.soft o = some e
  nl : ∀ l, HoonMap.get s.sofp l = none
  wok : WOK (wparOf s e) π g'

section step

variable {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {e : SoftCall} {π : Nat → Nat} {g' : Gen TM}

theorem SStep.other (_H : SStep s o e π g') {o2 : Nat} {e2 : SoftCall}
    (h2 : HoonMap.get (hyb s o g').soft o2 = some e2) : o2 ≠ o ∧ HoonMap.get s.soft o2 = some e2 := by
  rw [hyb_soft] at h2
  by_cases h : o2 = o
  · rw [if_pos h] at h2; cases h2
  · rw [if_neg h] at h2; exact ⟨h, h2⟩

theorem SStep.soft_none (_H : SStep s o e π g') {x : Nat} (h : HoonMap.get s.soft x = none) :
    HoonMap.get (hyb s o g').soft x = none := by
  rw [hyb_soft]
  split
  · rfl
  · exact h

/-- A label of an open call other than the one closed is no owner. -/
theorem SStep.notOwn (H : SStep s o e π g') {o2 : Nat} {e2 : SoftCall} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) {x : Nat} (hx : x ∈ ownL o2 e2) : ¬ (wparOf s e).Own x :=
  fun hO => H.sok.disj o2 e2 o e h2 H.he hne x hx (own_mem hO)

/-- A block behind at a label below the old `bo-gen` that is no owner is the old block. -/
theorem SStep.blk_old (H : SStep s o e π g') {x : Nat} {b : Blob} (hb : HoonMap.get g'.blocks x = some b)
    (hx : ¬ (wparOf s e).Own x) (hlt : x < s.g.bo) : HoonMap.get s.g.blocks x = some b := by
  rcases (H.wok.blk x b hb).2 with h | h
  · exact h
  · have := h.own
    rw [H.wok.idp x hlt] at this
    exact absurd this hx

/-- An old block at a label that is no owner is still there. -/
theorem SStep.keep_old (H : SStep s o e π g') {x : Nat} {b : Blob} (hb : HoonMap.get s.g.blocks x = some b)
    (hx : ¬ (wparOf s e).Own x) : HoonMap.get g'.blocks x = some b := by
  have h := H.wok.keep x b hb
  cases h' : HoonMap.get g'.blocks x with
  | none => rw [h'] at h; cases h
  | some b' =>
    have := H.blk_old h' hx (H.sok.ok.lab x b hb).1
    rw [hb] at this
    cases this
    rfl

theorem HStep.toS (H : HStep need s o e π g') : SStep s o e π g' := ⟨H.all.sok, H.he, H.nl, H.wok⟩

theorem HStep.other (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall}
    (h2 : HoonMap.get (hyb s o g').soft o2 = some e2) : o2 ≠ o ∧ HoonMap.get s.soft o2 = some e2 := H.toS.other h2

theorem HStep.soft_none (H : HStep need s o e π g') {x : Nat} (h : HoonMap.get s.soft x = none) :
    HoonMap.get (hyb s o g').soft x = none := H.toS.soft_none h

theorem HStep.notOwn (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) {x : Nat} (hx : x ∈ ownL o2 e2) : ¬ (wparOf s e).Own x :=
  H.toS.notOwn hne h2 hx

theorem HStep.blk_old (H : HStep need s o e π g') {x : Nat} {b : Blob} (hb : HoonMap.get g'.blocks x = some b)
    (hx : ¬ (wparOf s e).Own x) (hlt : x < s.g.bo) : HoonMap.get s.g.blocks x = some b := H.toS.blk_old hb hx hlt

theorem HStep.keep_old (H : HStep need s o e π g') {x : Nat} {b : Blob} (hb : HoonMap.get s.g.blocks x = some b)
    (hx : ¬ (wparOf s e).Own x) : HoonMap.get g'.blocks x = some b := H.toS.keep_old hb hx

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
  refine ⟨K.aux, ⟨pla, H.keep_old hp (hno (by simp [ownL])), hf⟩, ?_,
    K.epiN, H.soft_none K.epiNB, H.soft_none K.plainNB,
    H.predOld (H.all.ex.lt o2 e2 h2 _ (by simp [ownL])) (hno (by simp [ownL])) K.plainPred,
    fun o' e' h => K.outP o' e' (H.other h).2, H.aftN h2 hk K.aftN, ?_, ?_⟩
  · intro epi hE' bO hb y hy
    have hE : HoonMap.get s.g.blocks ep = some epi :=
      H.blk_old hE' (hno hep) (H.all.ok.soft.epi o2 e2 h2 hk2 ep body K.aux)
    rw [hc] at hy ⊢
    exact H.fd (K.epi epi hE bO (hbO bO hb) y hy)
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
    obtain ⟨t1, t2, t3⟩ := H.all.ex.tries o2 e2 h2 g' (fun k _ => by rw [← hc]; rfl) H.wok.re axs opsC topsC g1 hax
      hcut hne'
    exact ⟨fun bO hb => t1 bO (hbO bO hb), t2, t3⟩
  · intro hk hr
    obtain ⟨ep, body, K⟩ := C.k2 hk hr
    exact ⟨ep, body, H.k2 hne h2 K hk hr⟩

/-! ## 5. The step: the state, the clauses beside, the requests, the start -/

/-- **`StOK` behind the step.**  The rank of a label behind is the old rank of its owner, then the label
itself among the labels of one owner (a block of the step jumps to blocks of its owner emitted before it). -/
theorem SStep.stOK (H : SStep s o e π g') : StOK (hyb s o g') := by
  have hok := H.sok.ok
  have hc : (hyb s o g').g.cond = s.g.cond := H.wok.cond
  have htg : g'.tags = s.g.tags := H.wok.tags
  have hbo : s.g.bo ≤ g'.bo := H.wok.bo
  have hre : s.g.re ≤ g'.re := H.wok.re
  have blk : ∀ x b, HoonMap.get g'.blocks x = some b →
      HoonMap.get s.g.blocks x = some b ∨ Chg (wparOf s e) π g' x b := fun x b hb => (H.wok.blk x b hb).2
  have hnb : ∀ x b, Chg (wparOf s e) π g' x b → ∀ t ∈ finTargets b.fin,
      HoonMap.get (hyb s o g').soft t = none := by
    intro x b hC t ht
    cases h : HoonMap.get (hyb s o g').soft t with
    | none => rfl
    | some c =>
      obtain ⟨hto, hc'⟩ := H.other h
      have hlt := hok.key_lt hc'
      rcases (hC.tgt t ht).2 with ⟨h1, _⟩ | ⟨b0, hb0, ht0⟩
      · exact absurd hlt (Nat.not_lt.2 h1)
      · rw [H.wok.idp t hlt] at ht0
        have := (hok.dom.pred _ b0 hb0 t ht0 c hc').1
        exact absurd (show (wparOf s e).Own c.head from this ▸ hC.own) (H.notOwn hto hc' (by simp [ownL]))
  -- (ZERO): every label that the step may write at holds a block before the step
  have hown : ∀ R, (wparOf s e).Own R → (HoonMap.get s.g.blocks R).isSome = true := by
    intro R hR
    have S := hok.dom.shape o e H.he
    rcases hR with hR | hR | hR | ⟨_, hR⟩
    · obtain ⟨b, hb, _⟩ := S.head; rw [hR, hb]; rfl
    · obtain ⟨b, hb, _⟩ := S.last; rw [hR, hb]; rfl
    · have hk := S.kin
      by_cases k0 : e.kin = 0
      · rw [hR, S.plain0 k0]; rfl
      · by_cases k1 : e.kin = 1
        · rw [hR, S.plain1 k1]; rfl
        · obtain ⟨b, hb, _⟩ := S.plain2 (by omega); rw [hR, hb]; rfl
    · unfold epiOf at hR
      cases ha : e.aux with
      | none => rw [ha] at hR; cases hR
      | some a =>
        rw [ha] at hR
        by_cases k2 : e.kin = 2
        · simp [k2] at hR
          obtain ⟨b, hb, _⟩ := S.epi k2 a.1 a.2 (by rw [ha])
          rw [hR, hb]; rfl
        · simp [k2] at hR
  have hzero : 0 < g'.bo ∧ HoonMap.get g'.blocks 0 = none := by
    refine ⟨Nat.lt_of_lt_of_le hok.zero.1 hbo, ?_⟩
    cases hb0 : HoonMap.get g'.blocks 0 with
    | none => rfl
    | some b =>
      rcases blk 0 b hb0 with h0 | hC
      · rw [hok.zero.2] at h0; cases h0
      · have hO := hC.own
        rw [H.wok.idp 0 hok.zero.1] at hO
        have := hown 0 hO
        rw [hok.zero.2] at this; cases this
  refine ⟨H.wok.nodrop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzero⟩
  · intro x b hb
    refine ⟨(H.wok.blk x b hb).1, fun t ht => ?_⟩
    rcases blk x b hb with h0 | hC
    · exact Nat.lt_of_lt_of_le ((hok.lab x b h0).2 t ht) hbo
    · exact (hC.tgt t ht).1
  · obtain ⟨rank, hr1, hr2⟩ := hok.acyc
    refine ⟨fun x => rank (π x) * (g'.bo + 1) + (if x < s.g.bo then g'.bo else x), ?_, ?_⟩
    · intro x b hb t ht
      show rank (π t) * (g'.bo + 1) + (if t < s.g.bo then g'.bo else t) <
        rank (π x) * (g'.bo + 1) + (if x < s.g.bo then g'.bo else x)
      rcases blk x b hb with h0 | hC
      · have hl := hok.lab x b h0
        rw [H.wok.idp x hl.1, H.wok.idp t (hl.2 t ht), if_pos hl.1, if_pos (hl.2 t ht)]
        exact rank_lt (hr1 x b h0 t ht) (Nat.le_refl _)
      · obtain ⟨htlt, hcase⟩ := hC.tgt t ht
        rcases hcase with ⟨h1, e1, h3⟩ | ⟨b0, hb0, ht0⟩
        · have h1 : s.g.bo ≤ t := h1
          have h3 : x < s.g.bo ∨ t < x := h3
          rw [e1, if_neg (Nat.not_lt.2 h1)]
          split <;> omega
        · refine rank_lt (hr1 (π x) b0 hb0 (π t) ht0) ?_
          split <;> omega
    · intro o2 e2 h2 hk
      obtain ⟨_, h2'⟩ := H.other h2
      have h3 := hok.key_lt h2'
      have h4 := hok.soft.out o2 e2 h2' hk
      show rank (π e2.out) * (g'.bo + 1) + (if e2.out < s.g.bo then g'.bo else e2.out) <
        rank (π o2) * (g'.bo + 1) + (if o2 < s.g.bo then g'.bo else o2)
      rw [H.wok.idp o2 h3, H.wok.idp e2.out h4, if_pos h3, if_pos h4]
      exact rank_lt (hr2 o2 e2 h2' hk) (Nat.le_refl _)
  · intro x b hb r hr
    rcases blk x b hb with h0 | hC
    · exact Nat.lt_of_lt_of_le (hok.defs x b h0 r hr) hre
    · exact (hC.regs r (defs_all hr)).1
  · intro k v hk
    rw [hc] at hk
    have := hok.cond k v hk
    exact ⟨Nat.lt_of_lt_of_le this.1 hre, Nat.lt_of_lt_of_le this.2 hre⟩
  · intro x b hb r hr
    rcases blk x b hb with h0 | hC
    · exact Nat.lt_of_lt_of_le (hok.uses x b h0 r hr) hre
    · exact (hC.regs r (List.mem_append.2 (Or.inr hr))).1
  · intro l p hl
    have hl : HoonMap.get s.sofp l = some p := hl
    rw [H.nl l] at hl; cases hl
  · intro x t ht
    have ht : HoonMap.get g'.tags x = some t := ht
    rw [htg] at ht
    exact Nat.lt_of_lt_of_le (hok.tagl x t ht) hbo
  · refine ⟨?_, ?_, ?_, ?_, ?_, hok.dom.nodes, ?_, ?_, fun o1 c1 o2 c2 h1 h2 hne x hx hx' =>
      hok.dom.apart o1 c1 o2 c2 (H.other h1).2 (H.other h2).2 hne x hx hx'⟩
    · intro x b hb t ht c hc'
      obtain ⟨_, hcs⟩ := H.other hc'
      rcases blk x b hb with h0 | hC
      · obtain ⟨d1, d2⟩ := hok.dom.pred x b h0 t ht c hcs
        exact ⟨d1, H.soft_none d2⟩
      · have := hnb x b hC t ht
        rw [this] at hc'; cases hc'
    · intro o2 c h2 hk
      exact H.soft_none (hok.dom.out o2 c (H.other h2).2 hk)
    · intro l sp c hl
      have hl : HoonMap.get s.sofp l = some sp := hl
      rw [H.nl l] at hl; cases hl
    · intro x b hb hx t ht
      have hx : (HoonMap.get g'.tags x).isSome = true := hx
      rw [htg] at hx
      rcases blk x b hb with h0 | hC
      · exact H.soft_none (hok.dom.tag x b h0 hx t ht)
      · exact hnb x b hC t ht
    · intro l sp c hl
      have hl : HoonMap.get s.sofp l = some sp := hl
      rw [H.nl l] at hl; cases hl
    · intro o2 c h2
      obtain ⟨hto, h2'⟩ := H.other h2
      have S := hok.dom.shape o2 c h2'
      have hno : ∀ {x}, x ∈ ownL o2 c → ¬ (wparOf s e).Own x := H.notOwn hto h2'
      obtain ⟨b1, g1, p1, f1⟩ := S.head
      obtain ⟨b2, g2, p2, f2⟩ := S.bond
      obtain ⟨b3, g3, p3, f3⟩ := S.last
      exact ⟨⟨b1, H.keep_old g1 (hno (by simp [ownL])), p1, f1⟩, ⟨b2, H.keep_old g2 (hno (by simp [ownL])), p2, f2⟩,
        ⟨b3, H.keep_old g3 (hno (by simp [ownL])), p3, f3⟩,
        (by show HoonMap.get g'.tags c.head = none; rw [htg]; exact S.htag),
        (by show HoonMap.get g'.tags c.last = none; rw [htg]; exact S.ltag),
        S.nodup, (by rw [hc]; exact S.nprox), S.nolax, S.bell,
        fun hk => H.keep_old (S.plain0 hk) (hno (by simp [ownL])), S.kin, S.pos, S.aux2,
        fun hk => (by rw [hc]; exact S.pronp hk), fun hk => (by
          obtain ⟨b, g, f⟩ := S.plain2 hk
          exact ⟨b, H.keep_old g (hno (by simp [ownL])), f⟩),
        fun hk => (by show HoonMap.get g'.tags c.plain = none; rw [htg]; exact S.ptag hk),
        fun b hb p hp => (by
          have h2k := H.keep_old g2 (hno (by simp [ownL]))
          have hb' : HoonMap.get g'.blocks o2 = some b := hb
          rw [h2k] at hb'; cases hb'
          exact S.bpure b2 g2 p hp),
        fun hk => H.keep_old (S.plain1 hk) (hno (by simp [ownL])),
        fun hk ep body ha => H.keep_old (S.plain2x hk ep body ha) (hno (by simp [ownL])),
        H.keep_old S.lastE (hno (by simp [ownL])), S.nolax2,
        fun hk ep body ha => (by
          obtain ⟨b, g, r⟩ := S.epi hk ep body ha
          exact ⟨b, H.keep_old g (hno (List.mem_append_right _ (mem_epiOf.2 ⟨hk, body, ha⟩))), r⟩),
        fun hk ep body ha => (by show HoonMap.get g'.tags ep = none; rw [htg]; exact S.etag hk ep body ha)⟩
    · intro o2 c h2
      exact H.soft_none (hok.dom.plainNB o2 c (H.other h2).2)
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun o2 e2 h2 hk2 ep body ha =>
      Nat.lt_of_lt_of_le (hok.soft.epi o2 e2 (H.other h2).2 hk2 ep body ha) hbo⟩
    · intro o2 e2 h2
      obtain ⟨_, h2'⟩ := H.other h2
      have := hok.soft.key o2 e2 h2'
      cases hb : HoonMap.get s.g.blocks o2 with
      | none => rw [hb] at this; cases this
      | some b => exact H.wok.keep o2 b hb
    · intro o2 e2 h2 hk
      exact Nat.lt_of_lt_of_le (hok.soft.out o2 e2 (H.other h2).2 hk) hbo
    · intro o2 e2 h2
      have := hok.soft.regs o2 e2 (H.other h2).2
      exact ⟨fun r hr => Nat.lt_of_lt_of_le (this.1 r hr) hre, fun hk => Nat.lt_of_lt_of_le (this.2 hk) hre⟩
    · intro o2 e2 h2 x hx
      have := hok.soft.req o2 e2 (H.other h2).2 x hx
      exact ⟨Nat.lt_of_lt_of_le this.1 hre, fun r hr => Nat.lt_of_lt_of_le (this.2 r hr) hre⟩
    · intro l p hl
      have hl : HoonMap.get s.sofp l = some p := hl
      rw [H.nl l] at hl; cases hl

theorem HStep.stOK (H : HStep need s o e π g') : StOK (hyb s o g') := H.toS.stOK

/-- The static part of the invariant behind the step. -/
theorem SStep.sok' (H : SStep s o e π g') : SOK (hyb s o g') := by
  refine ⟨H.stOK, fun o2 e2 h2 => H.sok.kin o2 e2 (H.other h2).2, fun o2 e2 h2 hk hr => ?_, fun o2 e2 h2 hk hr => ?_,
    fun o2 e2 o3 e3 h2 h3 => H.sok.disj o2 e2 o3 e3 (H.other h2).2 (H.other h3).2,
    fun o2 e2 h2 x hx => Nat.lt_of_lt_of_le (H.sok.lt o2 e2 (H.other h2).2 x hx) H.wok.bo⟩
  · obtain ⟨hne, h2'⟩ := H.other h2
    exact H.keep_old (H.sok.plain0 o2 e2 h2' hk hr) (H.notOwn hne h2' (by simp [ownL]))
  · obtain ⟨hne, h2'⟩ := H.other h2
    obtain ⟨pla, hp, hf⟩ := H.sok.plain2 o2 e2 h2' hk hr
    exact ⟨pla, H.keep_old hp (H.notOwn hne h2' (by simp [ownL])), hf⟩

theorem HStep.extra (H : HStep need s o e π g') : Extra (hyb s o g') := by
  have E := H.all.ex
  refine ⟨fun o2 e2 h2 => E.nodup o2 e2 (H.other h2).2,
    fun o2 e2 o3 e3 h2 h3 => E.disj o2 e2 o3 e3 (H.other h2).2 (H.other h3).2,
    fun o2 e2 h2 x hx => Nat.lt_of_lt_of_le (E.lt o2 e2 (H.other h2).2 x hx) H.wok.bo, ?_, ?_, ?_,
    fun o2 e2 o3 e3 h2 h3 => E.nedOth o2 e2 o3 e3 (H.other h2).2 (H.other h3).2⟩
  · intro o2 e2 h2 hk hr bO hbO x e' hR he' q hq r hrq
    obtain ⟨hne, h2'⟩ := H.other h2
    obtain ⟨_, he's⟩ := H.other he'
    have hbO' := H.blk_old hbO (H.notOwn hne h2' (by simp [ownL])) (H.all.ok.key_lt h2')
    have hRs := H.reach (H.all.ok.soft.out o2 e2 h2' hk) hR
    rw [H.wok.idp x (H.all.ok.key_lt he's)] at hRs
    rw [show (hyb s o g').g.cond = s.g.cond from H.wok.cond]
    exact H.fd (E.reqLive o2 e2 h2' hk hr bO hbO' x e' hRs he's q hq r hrq)
  · intro o2 e2 h2 g0 hg0 hre0 axs opsC topsC g1 hax hcut hne'
    obtain ⟨hne, h2'⟩ := H.other h2
    obtain ⟨t1, t2, t3⟩ := E.tries o2 e2 h2' g0
      (fun k hk => (hg0 k (Nat.lt_of_lt_of_le hk H.wok.re)).trans (by
        rw [show (hyb s o g').g.cond = s.g.cond from H.wok.cond]))
      (Nat.le_trans H.wok.re hre0) axs opsC topsC g1 hax hcut hne'
    exact ⟨fun bO hb => t1 bO (H.blk_old hb (H.notOwn hne h2' (by simp [ownL])) (H.all.ok.key_lt h2')), t2, t3⟩
  · intro o2 e2 h2 r hr z bz hbz hmem
    obtain ⟨hne, h2'⟩ := H.other h2
    rcases (H.wok.blk z bz hbz).2 with h | h
    · exact E.par o2 e2 h2' r hr z bz h hmem
    · rcases h.pars r hmem with ⟨q, hq, hrq⟩ | hge
      · exact E.nedOth o2 e2 o e h2' H.he hne q hq r hrq hr
      · exact absurd ((H.all.ok.soft.regs o2 e2 h2').1 r hr) (Nat.not_lt.2 hge)

/-- **THE HYBRID STEP**: the invariant holds behind one `softEmit`, of the calls left open. -/
theorem HStep.allOK (H : HStep need s o e π g') : AllOK need (hyb s o g') :=
  ⟨H.stOK, fun _ _ h2 => H.call (H.other h2).1 (H.other h2).2, H.extra⟩

theorem HStep.rq (H : HStep need s o e π g') {rq : List Req} (h : RqOK s rq) : RqOK (hyb s o g') rq :=
  ⟨fun q hq => Nat.lt_of_lt_of_le (h.lt q hq) H.wok.bo,
    fun q hq y hy => Nat.lt_of_lt_of_le (h.regs q hq y hy) H.wok.re,
    fun q hq o2 e2 h2 => h.free q hq o2 e2 (H.other h2).2⟩

theorem HStep.start (H : HStep need s o e π g') {o2 : Nat} {e2 : SoftCall} {t : Jmp} (hne : o2 ≠ o)
    (h2 : HoonMap.get s.soft o2 = some e2) (ht : t.there < s.g.bo) (h : StartOK s o2 e2 t) :
    StartOK (hyb s o g') o2 e2 t := by
  refine ⟨h.bond, h.last, fun r hr => Nat.lt_of_lt_of_le (h.args r hr) H.wok.re, fun hk ep body ha => ?_⟩
  obtain ⟨d1, d2⟩ := h.dom hk ep body ha
  refine ⟨fun hB => d1 ?_, d2⟩
  have hep : ep < s.g.bo := H.all.ex.lt o2 e2 h2 ep (List.mem_append.2 (Or.inr (mem_epiOf.2 ⟨hk, body, ha⟩)))
  have := H.before hne h2 hep hB
  rwa [H.wok.idp _ ht] at this

end step

/-! ## 6. The fold -/

/-- The step as one statement: behind `softEmit` of an open call of a state of the invariant with no soft
label, the invariant holds of the calls left open. -/
theorem allOK_hyb {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s)
    (hnl : ∀ l, HoonMap.get s.sofp l = none) {o : Nat} {e : SoftCall} (he : HoonMap.get s.soft o = some e)
    {g' : Gen TM} (hE : softEmit o e s.g = some ((), g')) : AllOK need (hyb s o g') := by
  obtain ⟨π, hW⟩ := softEmit_wok hA.sok he hE
  exact (HStep.mk hA he hnl hW).allOK

/-- **`HybOK` from the invariant**, the requests and the start jump at the one state behind `softRecord`. -/
theorem hybOK_of {need : Bell → Option NeedOrd} (rq : List Req) (t : Jmp) :
    ∀ (l : List (Nat × SoftCall)) (s : GenSf TM), AllOK need s → (∀ x, HoonMap.get s.sofp x = none) →
      (l.map (·.1)).Nodup → (∀ x e, (x, e) ∈ l → HoonMap.get s.soft x = some e) → RqOK s rq →
      t.there < s.g.bo → (∀ o e, HoonMap.get s.soft o = some e → StartOK s o e t) → HybOK need rq t s l := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s hA hnl hnd hmem hrq ht hst
    have he := hmem o e (List.mem_cons_self ..)
    refine ⟨hA.ok, hA.call o e he, hrq, hst o e he, fun g' hE => ?_⟩
    obtain ⟨π, hW⟩ := softEmit_wok hA.sok he hE
    have H : HStep need s o e π g' := ⟨hA, he, hnl, hW⟩
    have hnd' := List.nodup_cons.1 hnd
    refine ih (hyb s o g') H.allOK hnl hnd'.2 (fun x e' hx => ?_) (H.rq hrq) (Nat.lt_of_lt_of_le ht hW.bo)
      (fun o2 e2 h2 => H.start (H.other h2).1 (H.other h2).2 ht (hst o2 e2 (H.other h2).2))
    rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
    exact hmem x e' (List.mem_cons_of_mem _ hx)

/-- **`DoneOK` from the invariant at the one state behind `softRecord`** (with `RqOK` of the requests left and
`StartOK` of the start jump there). -/
theorem doneOK_of {need : Bell → Option NeedOrd} {w : World σ} {s : GenSf TM} {t : Jmp} {rq : List Req}
    (h : ∀ sR rq1 store1, softRecord (rq ++ w.frames) s w.store [] = some (sR, rq1, store1) →
      AllOK need ⟨sR.g, sR.soft, HoonMap.empty⟩ ∧ RqOK ⟨sR.g, sR.soft, HoonMap.empty⟩ rq1 ∧ t.there < sR.g.bo ∧
        ∀ o e, HoonMap.get sR.soft o = some e → StartOK ⟨sR.g, sR.soft, HoonMap.empty⟩ o e t) :
    DoneOK need w s t rq := by
  intro sR rq1 store1 hrec
  obtain ⟨hA, hrq, ht, hst⟩ := h sR rq1 store1 hrec
  exact hybOK_of rq1 t (TreapMap.tap sR.soft) ⟨sR.g, sR.soft, HoonMap.empty⟩ hA (fun x => HoonMap.get_empty x)
    (by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (TreapMap.tap_pairwise sR.soft).imp fun h => h.1)
    (fun x e hx => (TreapMap.mem_tap sR.soft x e).1 hx) hrq ht hst

/-- The fold of `+soft-done` over the open calls of a state of the invariant leaves a state of the invariant
with no call open. -/
theorem softDoneL_all {need : Bell → Option NeedOrd} : ∀ (l : List (Nat × SoftCall)) (s : GenSf TM) (gF : Gen TM),
    AllOK need s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → softDoneL softEmit l s.g = some ((), gF) →
    ∃ sf : TM SoftCall, AllOK need ⟨gF, sf, s.sofp⟩ ∧ ∀ x, HoonMap.get sf x = none := by
  intro l
  induction l with
  | nil =>
    intro s gF hA _ _ hmem hD
    have hD' : some ((), s.g) = some ((), gF) := hD
    cases hD'
    refine ⟨s.soft, hA, fun x => ?_⟩
    cases h : HoonMap.get s.soft x with
    | none => rfl
    | some e => exact absurd ((hmem x e).1 h) (List.not_mem_nil)
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s gF hA hnl hnd hmem hD
    have hD' : (softEmit o e >>= fun _ => softDoneL softEmit rest) s.g = some ((), gF) := hD
    obtain ⟨⟨⟩, g1, e1, e2⟩ := bindC_some hD'
    have he := (hmem o e).2 (List.mem_cons_self ..)
    obtain ⟨π, hW⟩ := softEmit_wok hA.sok he e1
    have H : HStep need s o e π g1 := ⟨hA, he, hnl, hW⟩
    have hnd' := List.nodup_cons.1 hnd
    refine ih (hyb s o g1) gF H.allOK hnl hnd'.2 (fun x e' => ⟨fun h => ?_, fun hx => ?_⟩) e2
    · obtain ⟨hxo, hs⟩ := H.other h
      rcases List.mem_cons.1 ((hmem x e').1 hs) with h1 | h1
      · cases h1; exact absurd rfl hxo
      · exact h1
    · rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
      exact (hmem x e').2 (List.mem_cons_of_mem _ hx)

/-- **For the finish track (D6): the registers of the code behind `+soft-done`.**  Of a state of the invariant
with no soft label: behind `+soft-done` (every call closed) every parameter of a block, every register that an op
defines, every register that an op or a terminator names, and every key and `def` of `cond.gen` is below
`re-gen`: `StOK.defs`, `StOK.uses`, `StOK.cond` of the closed state.  `softDone_stOK`: the whole `StOK` there,
at a `soft` with no call. -/
theorem softDone_stOK {need : Bell → Option NeedOrd} {st : GenSf TM} (hA : AllOK need st)
    (hnl : ∀ l, HoonMap.get st.sofp l = none) {g' : Gen TM} (h : softDone softEmit TreapMap.tap st = some g') :
    ∃ sf : TM SoftCall, StOK ⟨g', sf, st.sofp⟩ ∧ ∀ x, HoonMap.get sf x = none := by
  unfold Comp.softDone at h
  rw [if_neg (by rw [hA.ok.nodrop]; exact Bool.false_ne_true)] at h
  cases hl : softDoneL softEmit (TreapMap.tap st.soft) st.g with
  | none => rw [hl] at h; cases h
  | some p =>
    obtain ⟨⟨⟩, g⟩ := p
    rw [hl] at h
    cases h
    obtain ⟨sf, hA', hn⟩ := softDoneL_all (TreapMap.tap st.soft) st g hA hnl
      (by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (TreapMap.tap_pairwise st.soft).imp fun h => h.1)
      (fun x e => (TreapMap.mem_tap st.soft x e).symm) hl
    exact ⟨sf, hA'.ok, hn⟩

theorem softDone_regs {need : Bell → Option NeedOrd} {st : GenSf TM} (hA : AllOK need st)
    (hnl : ∀ l, HoonMap.get st.sofp l = none) {g' : Gen TM} (h : softDone softEmit TreapMap.tap st = some g') :
    (∀ o b, HoonMap.get g'.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < g'.re) ∧
    (∀ o b, HoonMap.get g'.blocks o = some b →
      ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < g'.re) ∧
    (∀ k v, HoonMap.get g'.cond k = some v → k < g'.re ∧ v.1 < g'.re) := by
  obtain ⟨sf, hS, _⟩ := softDone_stOK hA hnl h
  exact ⟨hS.defs, hS.uses, hS.cond⟩

/-! ## 7. The invariant does not read the soft labels; the closed state from the static part -/

theorem Reach.noLab {s : GenSf TM} {sp : TM SoftPart} {a x : Nat} (h : Reach ⟨s.g, s.soft, sp⟩ a x) :
    Reach s a x := by
  induction h with
  | refl => exact Reach.refl
  | @jmp x b j _ hb hj ih => exact Reach.jmp ih hb hj
  | @soft x c _ hc hk ih => exact Reach.soft ih hc hk

theorem K0OK.noLab {s : GenSf TM} {o : Nat} {e : SoftCall} (sp : TM SoftPart) (K : K0OK s o e) :
    K0OK ⟨s.g, s.soft, sp⟩ o e :=
  ⟨K.plain, K.proNP, K.plainNB, fun x h => K.aftN x h.noLab, fun bO hb x b h hx => K.live bO hb x b h.noLab hx,
    fun bO hb x e' h he' => K.hooks bO hb x e' h.noLab he'⟩

theorem K2OK.noLab {s : GenSf TM} {o : Nat} {e : SoftCall} {ep : Nat} {body : Noun} (sp : TM SoftPart)
    (K : K2OK s o e ep body) : K2OK ⟨s.g, s.soft, sp⟩ o e ep body :=
  ⟨K.aux, K.plain, K.epi, K.epiN, K.epiNB, K.plainNB, K.plainPred, K.outP, fun x h => K.aftN x h.noLab,
    fun bO hb x b h hne hx => K.live bO hb x b h.noLab hne hx,
    fun bO hb x e' h he' => K.hooks bO hb x e' h.noLab he'⟩

theorem CallOK.noLab {need : Bell → Option NeedOrd} {s : GenSf TM} {o : Nat} {e : SoftCall} (sp : TM SoftPart)
    (C : CallOK need s o e) : CallOK need ⟨s.g, s.soft, sp⟩ o e :=
  ⟨⟨C.req.nprox, C.req.src, C.req.nodup⟩, C.kin, C.env, C.lastPred, C.nedNP, C.outL, C.bond, C.tries,
    fun hk hr => (C.k0 hk hr).noLab sp, fun hk hr => by
      obtain ⟨ep, body, K⟩ := C.k2 hk hr
      exact ⟨ep, body, K.noLab sp⟩⟩

theorem Extra.noLab {s : GenSf TM} (sp : TM SoftPart) (E : Extra s) : Extra ⟨s.g, s.soft, sp⟩ :=
  ⟨E.nodup, E.disj, E.lt, fun o e h hk hr bO hb x e' hR he' => E.reqLive o e h hk hr bO hb x e' hR.noLab he',
    E.tries, E.par, E.nedOth⟩

theorem StOK.noLab {s : GenSf TM} (h : StOK s) {sp : TM SoftPart} (hsp : ∀ l, HoonMap.get sp l = none) :
    StOK ⟨s.g, s.soft, sp⟩ := by
  refine ⟨h.nodrop, h.lab, h.acyc, h.defs, h.cond, h.uses, fun l p hl => ?_, h.tagl,
    ⟨h.dom.pred, h.dom.out, fun l q c hl => ?_, h.dom.tag, fun l q c hl => ?_, NodesOK.ofNone hsp, h.dom.shape, h.dom.plainNB,
      h.dom.apart⟩,
    ⟨h.soft.key, h.soft.out, h.soft.regs, h.soft.req, fun l p hl => ?_, h.soft.epi⟩, h.zero⟩
  · have hl : HoonMap.get sp l = some p := hl
    rw [hsp l] at hl; cases hl
  · have hl : HoonMap.get sp l = some q := hl
    rw [hsp l] at hl; cases hl
  · have hl : HoonMap.get sp l = some q := hl
    rw [hsp l] at hl; cases hl
  · have hl : HoonMap.get sp l = some p := hl
    rw [hsp l] at hl; cases hl

/-- **The invariant with the soft labels dropped** (`CallOK` and `Extra` do not read `sofp.gen`). -/
theorem AllOK.noLab {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s) {sp : TM SoftPart}
    (hsp : ∀ l, HoonMap.get sp l = none) : AllOK need ⟨s.g, s.soft, sp⟩ :=
  ⟨hA.ok.noLab hsp, fun o e h => (hA.call o e h).noLab sp, hA.ex.noLab sp⟩

theorem SOK.noLab {s : GenSf TM} (h : SOK s) {sp : TM SoftPart} (hsp : ∀ l, HoonMap.get sp l = none) :
    SOK ⟨s.g, s.soft, sp⟩ := ⟨h.ok.noLab hsp, h.kin, h.plain0, h.plain2, h.disj, h.lt⟩

/-- `StOK` of the code of a state alone, with no soft call and no soft label. -/
theorem StOK.ofGen {s : GenSf TM} (h : StOK s) : StOK (GenSf.ofGen s.g) := by
  have hs : ∀ o, HoonMap.get (GenSf.ofGen s.g).soft o = none := fun o => HoonMap.get_empty o
  have hl : ∀ l, HoonMap.get (GenSf.ofGen s.g).sofp l = none := fun l => HoonMap.get_empty l
  obtain ⟨rank, hr1, _⟩ := h.acyc
  refine ⟨h.nodrop, h.lab, ⟨rank, hr1, fun o e he => ?_⟩, h.defs, h.cond, h.uses, fun l p hp => ?_, h.tagl,
    SoftDom.ofNone hs hl, ⟨fun o e he => ?_, fun o e he => ?_, fun o e he => ?_, fun o e he => ?_, fun l p hp => ?_,
      fun o e he => (by rw [hs o] at he; cases he)⟩, h.zero⟩
  · rw [hs o] at he; cases he
  · rw [hl l] at hp; cases hp
  · rw [hs o] at he; cases he
  · rw [hs o] at he; cases he
  · rw [hs o] at he; cases he
  · rw [hs o] at he; cases he
  · rw [hl l] at hp; cases hp

/-- The fold of `+soft-done` over the open calls of a state of the static part leaves such a state. -/
theorem softDoneL_sok : ∀ (l : List (Nat × SoftCall)) (s : GenSf TM) (gF : Gen TM),
    SOK s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, (x, e) ∈ l → HoonMap.get s.soft x = some e) → softDoneL softEmit l s.g = some ((), gF) →
    ∃ sf : TM SoftCall, SOK ⟨gF, sf, s.sofp⟩ := by
  intro l
  induction l with
  | nil =>
    intro s gF hA _ _ _ hD
    have hD' : some ((), s.g) = some ((), gF) := hD
    cases hD'
    exact ⟨s.soft, hA⟩
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s gF hA hnl hnd hmem hD
    have hD' : (softEmit o e >>= fun _ => softDoneL softEmit rest) s.g = some ((), gF) := hD
    obtain ⟨⟨⟩, g1, e1, e2⟩ := bindC_some hD'
    have he := hmem o e (List.mem_cons_self ..)
    obtain ⟨π, hW⟩ := softEmit_wok hA he e1
    have H : SStep s o e π g1 := ⟨hA, he, hnl, hW⟩
    have hnd' := List.nodup_cons.1 hnd
    refine ih (hyb s o g1) gF H.sok' hnl hnd'.2 (fun x e' hx => ?_) e2
    rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
    exact hmem x e' (List.mem_cons_of_mem _ hx)

/-- **For the finish track: the whole `StOK` of the closed state, from the static part of the invariant.**
Behind `+soft-done` of a state of `SOK` (every call closed) the code alone is a state of `StOK`.  `SOK` has no
clause about the body of the block of a bond, and none about the registers of the requests. -/
theorem softDone_ofGen {st : GenSf TM} (hS : SOK st) {g' : Gen TM}
    (h : softDone softEmit TreapMap.tap st = some g') : StOK (GenSf.ofGen g') := by
  have hS' : SOK ⟨st.g, st.soft, HoonMap.empty⟩ := hS.noLab (fun l => HoonMap.get_empty l)
  have h' : softDone softEmit TreapMap.tap (⟨st.g, st.soft, HoonMap.empty⟩ : GenSf TM) = some g' := h
  unfold Comp.softDone at h'
  rw [if_neg (by rw [hS.ok.nodrop]; exact Bool.false_ne_true)] at h'
  cases hl : softDoneL softEmit (TreapMap.tap st.soft) st.g with
  | none => rw [hl] at h'; cases h'
  | some p =>
    obtain ⟨⟨⟩, g⟩ := p
    rw [hl] at h'
    cases h'
    obtain ⟨sf, hF⟩ := softDoneL_sok (TreapMap.tap st.soft) ⟨st.g, st.soft, HoonMap.empty⟩ g hS'
      (fun l => HoonMap.get_empty l)
      (by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (TreapMap.tap_pairwise st.soft).imp fun h => h.1)
      (fun x e hx => (TreapMap.mem_tap st.soft x e).1 hx) hl
    exact hF.ok.ofGen

end Formalization.SkaModel.RunSpec
