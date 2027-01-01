import proofs.Total.CoEmit
import proofs.Total.CoDec
import proofs.Total.SoftFold
import proofs.Total.KerfProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The state behind `+coerce-lazy` against the state behind the walk (`CoerceMid` part (c))

`CoCtx nex s1 s3 nedF g2 St` collects what the instance of `CoDec` (`CoDec.lean`) for the two views of the compiler
reads: `PreOptN` of the walk, the walk of `+coerce-lazy` as a list of steps (`FoldSh`, `CoEmit.lean`), the
registers of `ned-final` (new, distinct), the facts of the walk's own bundle (`RunPost`: bounds of the need, the
block of `then.nex`, the gates of the entries), and four facts of the invariant of the open calls (heads are
injective; a register of the need of a request is no proxy; a block that jumps to the bond of an open call is the
head of that call; `then.nex` is no bond).

The steps: a call of `+coerce-sure` is one step (`kon = false`: the moves and the requests of an entry or of the
sure need) and, if `+whole-pre` conses for it, one more (`kon = true`: the conses, in front of the block of the
entry, of `then.nex`, or of the head block of the call of an entry at a soft label).  The last two facts are what
the conses in front of a head block need: the moves in front of the bond read them, and the head is the one block
that jumps to the bond (`CoInst.lean`, the instance of `C`).

This file has the context and its consequences on LISTS: which step belongs to which entry, the counts
(`CoCtx.dOne`: a register is defined at most once by all fronts and new requests), where a definition of a front
or of a new request comes from (a register of the need or a new one), and the requests of a head block before and
behind (`cels3`, `fills3`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Lazy

/-! ## Steps, fronts and requests -/

theorem step_ops {St : List CoStep} {e : CoStep} (he : e ∈ St) {r : Nat} (hr : r ∈ dsts e.K) :
    r ∈ dsts (coP St (coBlk e.sof e.o)) := by
  rw [dsts_coP]
  exact List.mem_flatMap.2 ⟨e, he, by rw [ite_eq_left rfl]; exact hr⟩

theorem ops_step {St : List CoStep} {k r : Nat} (h : r ∈ dsts (coP St k)) :
    ∃ e ∈ St, coBlk e.sof e.o = k ∧ r ∈ dsts e.K := by
  rw [dsts_coP] at h
  obtain ⟨e, he, hr⟩ := List.mem_flatMap.1 h
  by_cases hk : coBlk e.sof e.o = k
  · rw [ite_eq_left hk] at hr
    exact ⟨e, he, hk, hr⟩
  · rw [ite_eq_right hk] at hr
    cases hr

theorem step_req {St : List CoStep} {e : CoStep} (he : e ∈ St) {x : Nat} (hx : e.sof.map (·.o) = some x) {r : Nat}
    (hr : r ∈ reqRegs e.Q) : r ∈ reqRegs (coQ St x) := by
  rw [reqRegs_coQ]
  exact List.mem_flatMap.2 ⟨e, he, by rw [ite_eq_left hx]; exact hr⟩

theorem req_step {St : List CoStep} {x r : Nat} (h : r ∈ reqRegs (coQ St x)) :
    ∃ e ∈ St, e.sof.map (·.o) = some x ∧ r ∈ reqRegs e.Q := by
  rw [reqRegs_coQ] at h
  obtain ⟨e, he, hr⟩ := List.mem_flatMap.1 h
  by_cases hk : e.sof.map (·.o) = some x
  · rw [ite_eq_left hk] at hr
    exact ⟨e, he, hk, hr⟩
  · rw [ite_eq_right hk] at hr
    cases hr

theorem mem_coD_ops {St : List CoStep} {k r : Nat} (h : r ∈ dsts (coP St k)) : r ∈ coD St := by
  have h0 := coD_ops_req St k 0 r
  have h1 := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by omega)

theorem mem_coD_req {St : List CoStep} {x r : Nat} (h : r ∈ reqRegs (coQ St x)) : r ∈ coD St := by
  have h0 := coD_ops_req St 0 x r
  have h1 := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by omega)

theorem mem_coF {e : CoStep} {r : Nat} (hr : r ∈ e.F) : ∀ {St : List CoStep}, e ∈ St → r ∈ coF St
  | [], he => nomatch he
  | a :: St, he => by
    show r ∈ coF St ++ a.F
    rcases List.mem_cons.1 he with h | h
    · rw [← h]
      exact List.mem_append_right _ hr
    · exact List.mem_append_left _ (mem_coF hr h)

theorem count_flatMap_reverse {α : Type} (f : α → List Nat) (a : Nat) : ∀ l : List α,
    List.count a (l.reverse.flatMap f) = List.count a (l.flatMap f)
  | [] => rfl
  | x :: l => by
    rw [List.reverse_cons, List.flatMap_append, List.count_append, count_flatMap_reverse f a l]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append]
    omega

theorem flatMap_map' {α β γ : Type} (f : α → β) (g : β → List γ) : ∀ l : List α,
    (l.map f).flatMap g = l.flatMap fun x => g (f x)
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, flatMap_map' f g l]

/-! ## The requests of a head block -/

/-- The cell tests of the requests of the open calls whose head block is `k` (the first half of `reqOps`). -/
def celsOf (soft : TM SoftCall) (k : Nat) : List Pole :=
  ((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p => p.2.req.map fun q => Pole.cel q.1

/-- The fills of the requests of the open calls whose head block is `k` (the second half of `reqOps`). -/
def fillsOf (soft : TM SoftCall) (k : Nat) : List Pole :=
  ((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p =>
    p.2.req.flatMap fun q => fillOps (flattenNeed q.2.1)

theorem reqOps_split (soft : TM SoftCall) (k : Nat) : reqOps soft k = celsOf soft k ++ fillsOf soft k := rfl

/-- The new requests of the open calls whose head block is `k`. -/
def newQ (soft : TM SoftCall) (QA : Nat → List (Nat × Need × Nat × Nat)) (k : Nat) : List (Nat × Need × Nat × Nat) :=
  ((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p => QA p.1

theorem filter_head {sf : TM SoftCall} (hinj : HeadInj sf) {x : Nat} {e : SoftCall}
    (h : HoonMap.get sf x = some e) : ((TreapMap.tap sf).filter fun p => p.2.head == e.head) = [(x, e)] := by
  refine filter_one (fun p : Nat × SoftCall => p.1) _ _ ((TreapMap.tap_pairwise sf).imp fun h => h.1) (x, e)
    ((TreapMap.mem_tap sf x e).2 h) (by simp) ?_
  intro b hb hpb
  obtain ⟨y, e'⟩ := b
  have hy := (TreapMap.mem_tap sf y e').1 hb
  exact hinj y e' x e hy h (by simpa using hpb)

theorem filter_nohead {sf : TM SoftCall} {k : Nat} (h : ∀ x e, HoonMap.get sf x = some e → e.head ≠ k) :
    ((TreapMap.tap sf).filter fun p => p.2.head == k) = [] := by
  rw [List.filter_eq_nil_iff]
  intro b hb hpb
  obtain ⟨y, e'⟩ := b
  exact h y e' ((TreapMap.mem_tap sf y e').1 hb) (by simpa using hpb)

theorem dsts_fills (Q : List (Nat × Need × Nat × Nat)) :
    dsts (Q.flatMap fun q => fillOps (flattenNeed q.2.1)) = reqRegs Q := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    rw [List.flatMap_cons, dsts_append, ih, dsts_fill]
    rfl

section Req

variable {sf1 sf3 : TM SoftCall} {QA : Nat → List (Nat × Need × Nat × Nat)}

/-- The requests behind: the map of the open calls with the requests `QA x` in front of those of the call `x`. -/
theorem headInj_addQ (hs : ∀ x, HoonMap.get sf3 x = (HoonMap.get sf1 x).map (addQ (QA x))) (hinj : HeadInj sf1) :
    HeadInj sf3 := by
  intro x e x' e' h h' hh
  rw [hs x] at h
  rw [hs x'] at h'
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h'
  exact hinj x c x' c' hc hc' hh

theorem newQ_some (hinj : HeadInj sf1) {x : Nat} {e : SoftCall} (h : HoonMap.get sf1 x = some e) :
    newQ sf1 QA e.head = QA x := by
  unfold newQ
  rw [filter_head hinj h]
  simp

theorem newQ_none {k : Nat} (h : ∀ x e, HoonMap.get sf1 x = some e → e.head ≠ k) : newQ sf1 QA k = [] := by
  unfold newQ
  rw [filter_nohead h]
  rfl

theorem cels_addQ (hs : ∀ x, HoonMap.get sf3 x = (HoonMap.get sf1 x).map (addQ (QA x))) (hinj : HeadInj sf1)
    (k : Nat) : celsOf sf3 k = ((newQ sf1 QA k).map fun q => Pole.cel q.1) ++ celsOf sf1 k := by
  by_cases hex : ∃ x e, HoonMap.get sf1 x = some e ∧ e.head = k
  · obtain ⟨x, e, hx, rfl⟩ := hex
    have h3 : HoonMap.get sf3 x = some (addQ (QA x) e) := by rw [hs x, hx]; rfl
    have f3 := filter_head (headInj_addQ hs hinj) h3
    have f3' : ((TreapMap.tap sf3).filter fun p => p.2.head == e.head) = [(x, addQ (QA x) e)] := f3
    rw [newQ_some hinj hx]
    unfold celsOf
    rw [f3', filter_head hinj hx]
    simp [addQ]
  · have n1 : ∀ x e, HoonMap.get sf1 x = some e → e.head ≠ k := fun x e hx hh => hex ⟨x, e, hx, hh⟩
    have n3 : ∀ x e, HoonMap.get sf3 x = some e → e.head ≠ k := by
      intro x e hx hh
      rw [hs x] at hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact n1 x c hc hh
    rw [newQ_none n1]
    unfold celsOf
    rw [filter_nohead n1, filter_nohead n3]
    rfl

theorem fills_addQ (hs : ∀ x, HoonMap.get sf3 x = (HoonMap.get sf1 x).map (addQ (QA x))) (hinj : HeadInj sf1)
    (k : Nat) : fillsOf sf3 k =
      ((newQ sf1 QA k).flatMap fun q => fillOps (flattenNeed q.2.1)) ++ fillsOf sf1 k := by
  by_cases hex : ∃ x e, HoonMap.get sf1 x = some e ∧ e.head = k
  · obtain ⟨x, e, hx, rfl⟩ := hex
    have h3 : HoonMap.get sf3 x = some (addQ (QA x) e) := by rw [hs x, hx]; rfl
    have f3 := filter_head (headInj_addQ hs hinj) h3
    have f3' : ((TreapMap.tap sf3).filter fun p => p.2.head == e.head) = [(x, addQ (QA x) e)] := f3
    rw [newQ_some hinj hx]
    unfold fillsOf
    rw [f3', filter_head hinj hx]
    simp [addQ]
  · have n1 : ∀ x e, HoonMap.get sf1 x = some e → e.head ≠ k := fun x e hx hh => hex ⟨x, e, hx, hh⟩
    have n3 : ∀ x e, HoonMap.get sf3 x = some e → e.head ≠ k := by
      intro x e hx hh
      rw [hs x] at hx
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact n1 x c hc hh
    rw [newQ_none n1]
    unfold fillsOf
    rw [filter_nohead n1, filter_nohead n3]
    rfl

/-- A new request of a head block is a request of a step at the call of that head. -/
theorem mem_newQ {k : Nat} {q : Nat × Need × Nat × Nat} (h : q ∈ newQ sf1 QA k) :
    ∃ x e, HoonMap.get sf1 x = some e ∧ e.head = k ∧ q ∈ QA x := by
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 h
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  exact ⟨p.1, p.2, (TreapMap.mem_tap sf1 p.1 p.2).1 hp1, by simpa using hp2, hq⟩

/-- An old fill of a head block is a fill of a request of the call of that head. -/
theorem mem_dsts_fillsOf {k r : Nat} (h : r ∈ dsts (fillsOf sf1 k)) :
    ∃ x e q, HoonMap.get sf1 x = some e ∧ e.head = k ∧ q ∈ e.req ∧ r ∈ flattenNeed q.2.1 := by
  obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 h
  obtain ⟨p, hp, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  obtain ⟨q, hq, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hop
  cases hd
  exact ⟨p.1, p.2, q, (TreapMap.mem_tap sf1 p.1 p.2).1 hp1, by simpa using hp2, hq, hy⟩

/-- An old cell test of a head block reads the source of a request of the call of that head. -/
theorem mem_celsOf {k : Nat} {op : Pole} (h : op ∈ celsOf sf1 k) :
    ∃ x e q, HoonMap.get sf1 x = some e ∧ e.head = k ∧ q ∈ e.req ∧ op = Pole.cel q.1 := by
  obtain ⟨p, hp, hop⟩ := List.mem_flatMap.1 h
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hop
  exact ⟨p.1, p.2, q, (TreapMap.mem_tap sf1 p.1 p.2).1 hp1, by simpa using hp2, hq, rfl⟩

end Req

/-! ## The context -/

/-- **What the instance reads** (see the head of the file). -/
structure CoCtx (nex : NextL LS) (s1 s3 : GenSf TM) (nedF : Need) (g2 : Comp.Gen TM) (St : List CoStep) : Prop where
  hP : PreOptN nex s1
  fold : FoldSh nedF [] nex.th.there { s1 with g := g2 } s3 St
  steps : stepPairs St = entPairs nex.laz.ents ++ [(nex.th.there, flattenNeed nex.laz.sure.ned)]
  g2e : g2 = { s1.g with re := g2.re }
  re2 : s1.g.re ≤ g2.re
  gnd : (flattenNeed nedF).Nodup
  gfr : ∀ x ∈ flattenNeed nedF, s1.g.re ≤ x ∧ x < g2.re
  live : s1.g.drop = false
  lab : ∀ k b, HoonMap.get s1.g.blocks k = some b → 0 < k
  thargs : nex.th.args = []
  thblk : (HoonMap.get s1.g.blocks nex.th.there).isSome = true
  thplain : HoonMap.get s1.sofp nex.th.there = none
  sureLt : ∀ x ∈ flattenNeed nex.laz.sure.ned, x < s1.g.re
  entLt : ∀ e ∈ nex.laz.ents, ∀ x ∈ flattenNeed e.sure.ned, x < s1.g.re
  entPlain : ∀ e ∈ nex.laz.ents, HoonMap.get s1.sofp e.o = none → (HoonMap.get s1.g.blocks e.o).isSome = true
  entSoftL : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s1.sofp e.o = some p →
    (∃ c, HoonMap.get s1.soft p.o = some c) ∧ (HoonMap.get s1.g.blocks p.o).isSome = true
  hinj : HeadInj s1.soft
  nprox : ∀ o c, HoonMap.get s1.soft o = some c → ∀ q ∈ c.req, ∀ r ∈ flattenNeed q.2.1,
    HoonMap.get s1.g.cond r = none
  /-- (BOND-PRED) a block that jumps to the bond of an open call is the head block of that call: `SoftDom.pred` of
  the walk's invariant at the state behind `+coerce-lazy` -/
  bpred : ∀ x b, HoonMap.get s3.g.blocks x = some b → ∀ t ∈ finTargets b.fin, ∀ c,
    HoonMap.get s3.soft t = some c → c.head = x
  /-- `then.nex` is no bond of an open call: `StartOK.bond` at the state behind `+coerce-lazy` -/
  thnb : HoonMap.get s3.soft nex.th.there = none

variable {nex : NextL LS} {s1 s3 : GenSf TM} {nedF : Need} {g2 : Comp.Gen TM} {St : List CoStep}

theorem CoCtx.cond3 (X : CoCtx nex s1 s3 nedF g2 St) : s3.g.cond = s1.g.cond := by
  have h1 : s3.g.cond = g2.cond := X.fold.cond
  rw [h1, X.g2e]

theorem CoCtx.blocks3 (X : CoCtx nex s1 s3 nedF g2 St) (k : Nat) :
    HoonMap.get s3.g.blocks k = (HoonMap.get s1.g.blocks k).map (addB (coP St k)) := by
  have h1 : HoonMap.get s3.g.blocks k = (HoonMap.get g2.blocks k).map (addB (coP St k)) := X.fold.blocks k
  rw [h1, X.g2e]

theorem CoCtx.soft3 (X : CoCtx nex s1 s3 nedF g2 St) (k : Nat) :
    HoonMap.get s3.soft k = (HoonMap.get s1.soft k).map (addQ (coQ St k)) := X.fold.soft k

theorem CoCtx.drop3 (X : CoCtx nex s1 s3 nedF g2 St) : s3.g.drop = false := by
  have h1 : s3.g.drop = g2.drop := X.fold.drop
  rw [h1, X.g2e]
  exact X.live

theorem CoCtx.re3 (X : CoCtx nex s1 s3 nedF g2 St) : g2.re ≤ s3.g.re := X.fold.re

theorem CoCtx.needLt (X : CoCtx nex s1 s3 nedF g2 St) : ∀ x ∈ needRegs nex, x < s1.g.re := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact X.sureLt x hx
  · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
    exact X.entLt e he x hxe

theorem CoCtx.freshGe (X : CoCtx nex s1 s3 nedF g2 St) : ∀ a ∈ coF St, g2.re ≤ a ∧ a < s3.g.re := X.fold.fresh

/-- A step of conses is at a block, has no soft label, no need and no request. -/
theorem CoCtx.stepKon (X : CoCtx nex s1 s3 nedF g2 St) {e : CoStep} (he : e ∈ St) (hk : e.kon = true) :
    e.sof = none ∧ e.need = [] ∧ e.Q = [] ∧ (HoonMap.get s1.g.blocks e.o).isSome = true := by
  obtain ⟨h1, h2, -, h3, -⟩ := X.fold.kon e he hk
  have h3' : (HoonMap.get g2.blocks e.o).isSome = true := h3
  rw [X.g2e] at h3'
  exact ⟨h1, h2, X.fold.noq e he h1, h3'⟩

/-- A step at a soft label is no step of conses. -/
theorem CoCtx.stepSoft (X : CoCtx nex s1 s3 nedF g2 St) {e : CoStep} (he : e ∈ St) {x : Nat}
    (hx : e.sof.map (·.o) = some x) : e.kon = false := by
  cases hk : e.kon with
  | false => rfl
  | true =>
    rw [(X.stepKon he hk).1] at hx
    cases hx

theorem mem_noKon {St : List CoStep} {e : CoStep} : e ∈ (St.filter fun e => !e.kon) ↔ e ∈ St ∧ e.kon = false := by
  rw [List.mem_filter]
  cases e.kon <;> simp

/-- A pair of the steps is the pair of a step that is no step of conses. -/
theorem mem_stepPairs {St : List CoStep} {p : Nat × List Nat} :
    p ∈ stepPairs St ↔ ∃ e ∈ St, e.kon = false ∧ (e.o, e.need) = p := by
  unfold stepPairs
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (mem_noKon.1 he).1, (mem_noKon.1 he).2, rfl⟩
  · rintro ⟨e, he, hk, rfl⟩
    exact ⟨e, mem_noKon.2 ⟨he, hk⟩, rfl⟩

/-- A step that is no step of conses is that of the sure need or that of an entry. -/
theorem CoCtx.stepAll (X : CoCtx nex s1 s3 nedF g2 St) : ∀ e ∈ St, e.kon = false →
    e.sof = HoonMap.get s1.sofp e.o ∧
    ((e.o = nex.th.there ∧ e.need = flattenNeed nex.laz.sure.ned) ∨
      ∃ ent ∈ nex.laz.ents, e.o = ent.o ∧ e.need = flattenNeed ent.sure.ned) := by
  intro e he hk
  refine ⟨X.fold.sof e he hk, ?_⟩
  have hm : (e.o, e.need) ∈ stepPairs St := mem_stepPairs.2 ⟨e, he, hk, rfl⟩
  rw [X.steps] at hm
  rcases List.mem_append.1 hm with h | h
  · unfold entPairs at h
    obtain ⟨ent, hent, e1⟩ := List.mem_map.1 (List.mem_reverse.1 h)
    have e2 := Prod.mk.inj e1
    exact Or.inr ⟨ent, hent, e2.1.symm, e2.2.symm⟩
  · have e1 := List.mem_singleton.1 h
    have e2 := Prod.mk.inj e1
    exact Or.inl ⟨e2.1, e2.2⟩

theorem CoCtx.stepSure (X : CoCtx nex s1 s3 nedF g2 St) :
    ∃ e ∈ St, e.o = nex.th.there ∧ e.need = flattenNeed nex.laz.sure.ned ∧ e.sof = none := by
  have hm : (nex.th.there, flattenNeed nex.laz.sure.ned) ∈ stepPairs St := by
    rw [X.steps]
    exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  obtain ⟨e, he, hk, e1⟩ := mem_stepPairs.1 hm
  have e2 := Prod.mk.inj e1
  refine ⟨e, he, e2.1, e2.2, ?_⟩
  rw [(X.stepAll e he hk).1, e2.1]
  exact X.thplain

theorem CoCtx.stepEnt (X : CoCtx nex s1 s3 nedF g2 St) : ∀ ent ∈ nex.laz.ents,
    ∃ e ∈ St, e.o = ent.o ∧ e.need = flattenNeed ent.sure.ned ∧ e.sof = HoonMap.get s1.sofp ent.o := by
  intro ent hent
  have hm : (ent.o, flattenNeed ent.sure.ned) ∈ stepPairs St := by
    rw [X.steps]
    refine List.mem_append_left _ ?_
    unfold entPairs
    exact List.mem_reverse.2 (List.mem_map.2 ⟨ent, hent, rfl⟩)
  obtain ⟨e, he, hk, e1⟩ := mem_stepPairs.1 hm
  have e2 := Prod.mk.inj e1
  refine ⟨e, he, e2.1, e2.2, ?_⟩
  rw [(X.stepAll e he hk).1, e2.1]

/-- The steps of conses have no need: the needs of all steps are those of the other steps. -/
theorem need_noKon : ∀ (St : List CoStep), (∀ e ∈ St, e.kon = true → e.need = []) →
    (St.flatMap fun e => e.need) = (St.filter fun e => !e.kon).flatMap fun e => e.need
  | [], _ => rfl
  | e :: St, h => by
    have ih := need_noKon St fun e he => h e (List.mem_cons_of_mem _ he)
    cases hk : e.kon with
    | false =>
      rw [List.filter_cons_of_pos (by simp [hk]), List.flatMap_cons, List.flatMap_cons, ih]
    | true =>
      rw [List.filter_cons_of_neg (by simp [hk]), List.flatMap_cons, h e List.mem_cons_self hk, ih]
      rfl

/-- The needs of the steps are, counted, the registers of the need. -/
theorem CoCtx.needCount (X : CoCtx nex s1 s3 nedF g2 St) (a : Nat) :
    List.count a (St.flatMap fun e => e.need) = List.count a (needRegs nex) := by
  have e1 : (St.flatMap fun e => e.need) = (stepPairs St).flatMap (fun p : Nat × List Nat => p.2) := by
    rw [need_noKon St fun e he hk => (X.fold.kon e he hk).2.1]
    exact (flatMap_map' (fun e : CoStep => (e.o, e.need)) (fun p : Nat × List Nat => p.2) _).symm
  rw [e1, X.steps, List.flatMap_append, List.count_append]
  unfold entPairs needRegs
  rw [count_flatMap_reverse, flatMap_map', List.count_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  omega

/-- A register is defined at most once by all the fronts and all the new requests. -/
theorem CoCtx.dOne (X : CoCtx nex s1 s3 nedF g2 St) (a : Nat) : List.count a (coD St) ≤ 1 := by
  rw [X.fold.count a, X.needCount a]
  have h1 := List.nodup_iff_count.1 X.hP.need.1 a
  have h2 := List.nodup_iff_count.1 X.fold.nd a
  by_cases hm : a ∈ needRegs nex
  · have h3 : List.count a (coF St) = 0 := List.count_eq_zero_of_not_mem fun hf => by
      have := X.needLt a hm
      have := (X.freshGe a hf).1
      have := X.re2
      omega
    omega
  · have h3 : List.count a (needRegs nex) = 0 := List.count_eq_zero_of_not_mem hm
    omega

/-- A definition of a front or of a new request is a register of the need or a new register. -/
theorem CoCtx.dMem (X : CoCtx nex s1 s3 nedF g2 St) {a : Nat} (h : a ∈ coD St) : a ∈ needRegs nex ∨ a ∈ coF St := by
  have h1 := List.count_pos_iff.2 h
  rw [X.fold.count a, X.needCount a] at h1
  by_cases hm : a ∈ needRegs nex
  · exact Or.inl hm
  · have h3 : List.count a (needRegs nex) = 0 := List.count_eq_zero_of_not_mem hm
    exact Or.inr (List.count_pos_iff.1 (by omega))

/-- A register of the need of a step is defined by the step: by an op or by a request. -/
theorem CoCtx.stepCover (X : CoCtx nex s1 s3 nedF g2 St) {e : CoStep} (he : e ∈ St) {r : Nat} (hr : r ∈ e.need) :
    r ∈ dsts e.K ∨ r ∈ reqRegs e.Q := by
  have h1 := X.fold.cnt e he r
  have h2 := List.count_pos_iff.2 hr
  by_cases hk : r ∈ dsts e.K
  · exact Or.inl hk
  · have h3 : List.count r (dsts e.K) = 0 := List.count_eq_zero_of_not_mem hk
    exact Or.inr (List.count_pos_iff.1 (by omega))

/-- What a step defines is a register of its need or a new register. -/
theorem CoCtx.stepFrom (X : CoCtx nex s1 s3 nedF g2 St) {e : CoStep} (he : e ∈ St) {r : Nat}
    (hr : r ∈ dsts e.K ∨ r ∈ reqRegs e.Q) : r ∈ e.need ∨ r ∈ coF St := by
  have h1 := X.fold.cnt e he r
  have h2 : 0 < List.count r (dsts e.K) + List.count r (reqRegs e.Q) := by
    rcases hr with hr | hr
    · have := List.count_pos_iff.2 hr; omega
    · have := List.count_pos_iff.2 hr; omega
  by_cases hk : r ∈ e.need
  · exact Or.inl hk
  · have h3 : List.count r e.need = 0 := List.count_eq_zero_of_not_mem hk
    exact Or.inr (mem_coF (List.count_pos_iff.1 (by omega)) he)

/-- A register of the need or a new register is no proxy. -/
theorem CoCtx.newFix (X : CoCtx nex s1 s3 nedF g2 St) {a : Nat} (h : a ∈ needRegs nex ∨ s1.g.re ≤ a) :
    HoonMap.get s1.g.cond a = none := by
  rcases h with h | h
  · exact X.hP.need.2 a h
  · cases hc : HoonMap.get s1.g.cond a with
    | none => rfl
    | some e =>
      have := (X.hP.regs.2.2 a e hc).1
      omega

/-- The class of a definition of a front or of a new request. -/
theorem CoCtx.dClass (X : CoCtx nex s1 s3 nedF g2 St) {a : Nat} (h : a ∈ coD St) :
    a ∈ needRegs nex ∨ g2.re ≤ a :=
  (X.dMem h).imp id fun hf => (X.freshGe a hf).1

/-- The source of a new request is a given register or a destination of a front (a register that `+whole-pre`
consed, in front of the block of `then.nex` or of the head block of the call). -/
theorem CoCtx.srcClass (X : CoCtx nex s1 s3 nedF g2 St) {x : Nat} {q : Nat × Need × Nat × Nat}
    (h : q ∈ coQ St x) : q.1 ∈ flattenNeed nedF ∨ q.1 ∈ coD St := by
  rcases X.fold.srcQ x q h with c | c | ⟨_, _, _, _, _, _, _, c⟩
  · exact Or.inl c
  · exact Or.inr (mem_coD_ops c)
  · exact Or.inr (mem_coD_ops c)

/-- An op of a front reads a given register or a destination of a front (of its own block, of the block of
`then.nex`, or of the head block of the call whose bond the block is). -/
theorem CoCtx.rdClass (X : CoCtx nex s1 s3 nedF g2 St) {k i : Nat} {op : Pole} (h : (coP St k)[i]? = some op)
    {x : Nat} (hx : x ∈ aliasReads op) : x ∈ flattenNeed nedF ∨ x ∈ coD St := by
  rcases (X.fold.rdP k).get i op h x hx with (c | ⟨-, c⟩ | ⟨_, _, _, _, _, _, _, c⟩) | c
  · exact Or.inl c
  · exact Or.inr (mem_coD_ops c)
  · exact Or.inr (mem_coD_ops c)
  · exact Or.inr (mem_coD_ops (List.mem_filterMap.2 (by
      obtain ⟨o, ho, hd⟩ := List.mem_filterMap.1 c
      exact ⟨o, List.mem_of_mem_take ho, hd⟩)))

end Formalization.SkaModel.Total
