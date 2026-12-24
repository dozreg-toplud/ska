import lemmas.RunS.RunSoftRest
import lemmas.RunS.RunSoftAsk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (TRIES-ANY-RE) from three facts of each recorded request (track RN1, thirty-first run, Fable 5.2, 2026-12-20)

`TriesAt s o e` (`RunSoftHyb.lean`) speaks of the cuts of ALL the recorded requests of an open call, made at any
`gen` that agrees with the state's: (FREE-YES), (COVER), (TOPS-APART).  This file takes it apart per request.

1. `cutTops`: the parts that `+soft-cut` hands on for one request, as a function of the request's need, node and
   prefix alone (node and need of each part; no register, no table, no `gen`).  `softCutM_tops`,
   `softCutsM_tops`: the cuts hand on exactly these, in the order of the requests.
2. `cutTops_under`: the parts of one request are parts of its node and pairwise apart; none when the node is 0.
3. `coverAtS_app`: (COVER) of two lists of parts is (COVER) of both together.
4. `ReqsOK s o e`, the three facts: the nodes of the recorded requests are pairwise apart (`nodes`); (COVER)
   holds of the parts of each request alone (`cov`); no op of the body of the block of the bond names a register
   of the need of a try of a request (`free`).  **`ReqsOK.tries`: they give `TriesAt s o e`**, with no premise on
   the `gen` of the cuts and none that there is a try.
5. `ReqsOK.ask`: **the step per ask**: behind `+soft-ask` of a request `q` at the call `c` the three facts hold
   again when the node of `q` is apart from the node of every recorded request, (COVER) holds of the parts of
   `q` alone, and no op of the body of the bond names a register of the need of a try of `q`.  These three are
   exactly what an ask owes.  `ReqsOK.other`: the facts of the other open calls are untouched.

Executed: harness H57 (`relink/h55`), rows `s7ReqNodes`, `s7Cov1`, `s7Free1`, `s7Under1`, `s7Cover0`,
`s7Apart0` at the state behind every sub-run. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. The parts handed on, without registers -/

/-- The need of the try of a part handed on: a cell, a `%both` as its pair. -/
def tryNeed : Need → Option Need
  | Need.pair h t => some (Need.pair h t)
  | Need.both _ h t => some (Need.pair h t)
  | _ => Option.none

/-- The registers of the needs of the tries of a list of parts (node, need). -/
def triesRegs (L : List (Nat × Need)) : List Nat :=
  ((L.filterMap fun p => tryNeed p.2).map flattenNeed).flatten

/-- **The parts that `+soft-cut` hands on for a need at a node and a prefix** (node, need), in the order of the
cut.  Where the cut crashes the value has no meaning. -/
def cutTops (sur : NeedOrd) (k : Sock) : Need → Nat → Nat → List (Nat × Need)
  | Need.none, _, _ => []
  | Need.lax _ _ _ _, _, _ => []
  | Need.this r, node, pre => if node ≠ 0 ∧ pre = 1 then [(node, Need.this r)] else []
  | Need.pair h t, node, pre =>
    if node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false then [(node, Need.pair h t)] else
      cutTops sur k h ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
      cutTops sur k t ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.2
  | Need.both r h t, node, pre =>
    if node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false then [(node, Need.both r h t)] else
      cutTops sur k h ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
      cutTops sur k t ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.2

/-- The parts of a request. -/
def reqTops (sur : NeedOrd) (k : Sock) (q : Nat × Need × Nat × Nat) : List (Nat × Need) :=
  cutTops sur k q.2.1 q.2.2.1 q.2.2.2

/-- A cut hands on the parts `L node pre`. -/
def TopsSpec (f : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM) (L : Nat → Nat → List (Nat × Need)) : Prop :=
  ∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk),
    f src x node pre got chk g = some ((ops, tops, got', chk'), g') →
    (tops.map fun t => (t.1, t.2.2)) = L node pre

theorem cutGo_tops (org : Nat) {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM}
    {Lh Lt : Nat → Nat → List (Nat × Need)} (hh : TopsSpec fh Lh) (ht : TopsSpec ft Lt) (pfx : List Pole)
    (useH useT : Bool) (src x : Nat) (ph pt : Nat × Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM)
    (ops : List Pole) (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGo org pfx useH useT fh ft src x ph pt got chk g = some ((ops, tops, got', chk'), g')) :
    (tops.map fun t => (t.1, t.2.2)) = Lh ph.1 ph.2 ++ Lt pt.1 pt.2 := by
  unfold cutGo at hk
  obtain ⟨rh, g1, e1, hk⟩ := bindC_some hk
  obtain ⟨rt, g2, e2, hk⟩ := bindC_some hk
  obtain ⟨⟨oa, ta, got3, chk2⟩, g3, eh, hk⟩ := bindC_some hk
  obtain ⟨⟨ob, tb, gotZ, chkZ⟩, gZ, et, hk⟩ := bindC_some hk
  have hk' := Option.some.inj hk
  cases hk'
  rw [List.map_append, hh _ _ _ _ _ _ _ _ _ _ _ _ eh, ht _ _ _ _ _ _ _ _ _ _ _ _ et]

theorem cutGoH_tops (sur : NeedOrd) (k : Sock) (org : Nat) (pfx : List Pole) {h t : Need}
    (hh : TopsSpec (fun s x n p g c => softCutM sur k org s h x n p g c) (cutTops sur k h))
    (ht : TopsSpec (fun s x n p g c => softCutM sur k org s t x n p g c) (cutTops sur k t))
    (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGoH sur k org pfx h t src x node pre got chk g = some ((ops, tops, got', chk'), g')) :
    (tops.map fun t => (t.1, t.2.2)) =
      cutTops sur k h ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
      cutTops sur k t ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 := by
  unfold cutGoH at hk
  cases hp : softHalves node pre with
  | none => rw [hp] at hk; simp [crashM] at hk
  | some pp =>
    obtain ⟨ph, pt⟩ := pp
    rw [hp] at hk
    exact cutGo_tops org hh ht pfx _ _ src x ph pt got chk g g' ops tops got' chk' hk

/-- **One cut hands on `cutTops`.** -/
theorem softCutM_tops (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need),
    TopsSpec (fun src x node pre got chk => softCutM sur k org src ned x node pre got chk) (cutTops sur k ned)
  | Need.none => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    have hk' := Option.some.inj hk
    cases hk'
    rw [cutTops]; rfl
  | Need.lax _ _ _ _ => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    simp [softCutM, crashM] at hk
  | Need.this r => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    replace hk : softCutM (Map := TM) sur k org src (Need.this r) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM] at hk
    rw [cutTops]
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      rw [if_pos htop]; rfl
    · rw [if_neg htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      rw [if_neg htop]; rfl
  | Need.pair h t => by
    have IHh := softCutM_tops sur k org h
    have IHt := softCutM_tops sur k org t
    intro src x node pre got chk g g' ops tops got' chk' hk
    replace hk : softCutM (Map := TM) sur k org src (Need.pair h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_pair] at hk
    rw [cutTops]
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hsu : sureAt node sur k with
      | none => rw [hsu] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hsu] at hk
          have hk' := Option.some.inj hk
          cases hk'
          rw [if_pos ⟨htop.1, htop.2, rfl⟩]; rfl
        | true =>
          rw [hsu] at hk
          rw [if_neg (fun hc => by cases hc.2.2)]
          exact cutGoH_tops sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk
    · rw [if_neg htop] at hk
      rw [if_neg (fun hc => htop ⟨hc.1, hc.2.1⟩)]
      exact cutGoH_tops sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk
  | Need.both r h t => by
    have IHh := softCutM_tops sur k org h
    have IHt := softCutM_tops sur k org t
    intro src x node pre got chk g g' ops tops got' chk' hk
    replace hk : softCutM (Map := TM) sur k org src (Need.both r h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_both] at hk
    rw [cutTops]
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hsu : sureAt node sur k with
      | none => rw [hsu] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hsu] at hk
          have hk' := Option.some.inj hk
          cases hk'
          rw [if_pos ⟨htop.1, htop.2, rfl⟩]; rfl
        | true =>
          rw [hsu] at hk
          rw [if_neg (fun hc => by cases hc.2.2)]
          exact cutGoH_tops sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk
    · rw [if_neg htop] at hk
      rw [if_neg (fun hc => htop ⟨hc.1, hc.2.1⟩)]
      exact cutGoH_tops sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk

/-- **The loop over the requests hands on the parts of each request, in the order of the requests.** -/
theorem softCutsM_tops (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g g' : Gen TM) (ops : List Pole)
      (tops : List (Nat × Nat × Need)),
    softCutsM axs sur k reqs got chk acc g = some ((ops, tops), g') →
    (tops.map fun t => (t.1, t.2.2)) = (acc.2.map fun t => (t.1, t.2.2)) ++ reqs.flatMap (reqTops sur k)
  | [], got, chk, acc, g, g', ops, tops, hk => by
    have hk' : (some (acc, g) : Option ((List Pole × List (Nat × Nat × Need)) × Gen TM)) =
        some ((ops, tops), g') := hk
    cases hk'
    simp
  | (src, ned, node, pre) :: rest, got, chk, acc, g, g', ops, tops, hk => by
    obtain ⟨o, t, got1, chk1, g1, e1, e2⟩ := softCutsM_cons hk
    have h1 := softCutM_tops sur k _ ned src 1 node pre got chk g g1 o t got1 chk1 e1
    have h2 := softCutsM_tops axs sur k rest got1 chk1 _ g1 g' ops tops e2
    rw [h2, List.map_append, h1, List.flatMap_cons, List.append_assoc]
    rfl

/-! ## 2. The parts of one request are parts of its node, pairwise apart -/

/-- Two parts are apart: the node of none holds the node of the other. -/
def TApart (a b : Nat × Need) : Prop := ¬ under a.1 b.1 ∧ ¬ under b.1 a.1

theorem TApart.symm {a b : Nat × Need} (h : TApart a b) : TApart b a := ⟨h.2, h.1⟩

/-- The fact of the parts of a need at any node and prefix. -/
def UnderSpec (L : Nat → Nat → List (Nat × Need)) : Prop :=
  ∀ node pre, (node = 0 → L node pre = []) ∧
    (1 ≤ node → (∀ p ∈ L node pre, under node p.1) ∧ (L node pre).Pairwise TApart)

theorem halves_under {Lh Lt : Nat → Nat → List (Nat × Need)} (hh : UnderSpec Lh) (ht : UnderSpec Lt)
    (node pre : Nat) :
    (node = 0 → Lh ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
      Lt ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 = []) ∧
    (1 ≤ node →
      (∀ p ∈ Lh ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
        Lt ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2, under node p.1) ∧
      (Lh ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 ++
        Lt ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).Pairwise TApart) := by
  have z1 : ∀ p, Lh 0 p = [] := fun p => (hh 0 p).1 rfl
  have z2 : ∀ p, Lt 0 p = [] := fun p => (ht 0 p).1 rfl
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have e : softHalves node pre = some ((0, 1), (0, 1)) := by simp [softHalves, h0]
    rw [e]
    show Lh 0 1 ++ Lt 0 1 = []
    rw [z1, z2]; rfl
  · have hn0 : node ≠ 0 := by omega
    by_cases p1 : pre = 1
    · have e : softHalves node pre = some ((Hoon.pegF node 2, 1), (Hoon.pegF node 3, 1)) := by
        simp [softHalves, hn0, p1]
      rw [e]
      show (∀ p ∈ Lh (Hoon.pegF node 2) 1 ++ Lt (Hoon.pegF node 3) 1, under node p.1) ∧
        (Lh (Hoon.pegF node 2) 1 ++ Lt (Hoon.pegF node 3) 1).Pairwise TApart
      rw [pegF_2, pegF_3]
      obtain ⟨a1, a2⟩ := (hh (2 * node) 1).2 (by omega)
      obtain ⟨b1, b2⟩ := (ht (2 * node + 1) 1).2 (by omega)
      have c0 : under node (2 * node) := under_child h1 (i := 0) (by omega)
      have c1 : under node (2 * node + 1) := under_child h1 (i := 1) (by omega)
      refine ⟨fun p hp => ?_, List.pairwise_append.2 ⟨a2, b2, fun a ha b hb => ⟨fun hu => ?_, fun hu => ?_⟩⟩⟩
      · rcases List.mem_append.1 hp with h | h
        · exact under_trans c0 (a1 p h)
        · exact under_trans c1 (b1 p h)
      · have u0 : under (2 * node + 0) b.1 := under_trans (a1 a ha) hu
        have := under_sib h1 b.1 (i := 0) (j := 1) (by omega) (by omega) u0 (b1 b hb)
        omega
      · have u1 : under (2 * node + 1) a.1 := under_trans (b1 b hb) hu
        have u0 : under (2 * node + 0) a.1 := a1 a ha
        have := under_sib h1 a.1 (i := 0) (j := 1) (by omega) (by omega) u0 u1
        omega
    · by_cases p0 : pre = 0
      · have e : softHalves node pre = Option.none := by simp [softHalves, hn0, p0]
        rw [e]
        show (∀ p ∈ Lh 0 1 ++ Lt 0 1, under node p.1) ∧ (Lh 0 1 ++ Lt 0 1).Pairwise TApart
        rw [z1, z2]
        exact ⟨fun p hp => (by cases hp), List.Pairwise.nil⟩
      · by_cases hc : cap pre = 2
        · have e : softHalves node pre = some ((node, mas pre), (0, 1)) := by
            simp [softHalves, hn0, p1, p0, hc]
          rw [e]
          show (∀ p ∈ Lh node (mas pre) ++ Lt 0 1, under node p.1) ∧
            (Lh node (mas pre) ++ Lt 0 1).Pairwise TApart
          rw [z2, List.append_nil]
          exact (hh node (mas pre)).2 h1
        · have e : softHalves node pre = some ((0, 1), (node, mas pre)) := by
            simp [softHalves, hn0, p1, p0, hc]
          rw [e]
          show (∀ p ∈ Lh 0 1 ++ Lt node (mas pre), under node p.1) ∧
            (Lh 0 1 ++ Lt node (mas pre)).Pairwise TApart
          rw [z1, List.nil_append]
          exact (ht node (mas pre)).2 h1

theorem single_under (node : Nat) (n : Need) :
    (1 ≤ node → (∀ p ∈ [(node, n)], under node p.1) ∧ [(node, n)].Pairwise TApart) :=
  fun _ => ⟨fun p hp => by rw [List.mem_singleton.1 hp]; exact under_refl node, List.pairwise_singleton _ _⟩

/-- **The parts of one request are parts of its node and pairwise apart; there is none at the node 0.** -/
theorem cutTops_under (sur : NeedOrd) (k : Sock) : ∀ (ned : Need), UnderSpec (cutTops sur k ned)
  | Need.none => fun node pre => by
    rw [cutTops]; exact ⟨fun _ => rfl, fun _ => ⟨fun p hp => (by cases hp), List.Pairwise.nil⟩⟩
  | Need.lax _ _ _ _ => fun node pre => by
    rw [cutTops]; exact ⟨fun _ => rfl, fun _ => ⟨fun p hp => (by cases hp), List.Pairwise.nil⟩⟩
  | Need.this r => fun node pre => by
    rw [cutTops]
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop]
      exact ⟨fun h0 => absurd h0 htop.1, single_under node _⟩
    · rw [if_neg htop]
      exact ⟨fun _ => rfl, fun _ => ⟨fun p hp => (by cases hp), List.Pairwise.nil⟩⟩
  | Need.pair h t => fun node pre => by
    have IHh := cutTops_under sur k h
    have IHt := cutTops_under sur k t
    rw [cutTops]
    by_cases htop : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · rw [if_pos htop]
      exact ⟨fun h0 => absurd h0 htop.1, single_under node _⟩
    · rw [if_neg htop]
      exact halves_under IHh IHt node pre
  | Need.both r h t => fun node pre => by
    have IHh := cutTops_under sur k h
    have IHt := cutTops_under sur k t
    rw [cutTops]
    by_cases htop : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · rw [if_pos htop]
      exact ⟨fun h0 => absurd h0 htop.1, single_under node _⟩
    · rw [if_neg htop]
      exact halves_under IHh IHt node pre

/-- The parts of requests whose nodes are pairwise apart are pairwise apart. -/
theorem reqs_apart (sur : NeedOrd) (k : Sock) : ∀ (R : List (Nat × Need × Nat × Nat)),
    R.Pairwise (fun a b => NApart a.2.2.1 b.2.2.1) → (R.flatMap (reqTops sur k)).Pairwise TApart
  | [], _ => List.Pairwise.nil
  | q :: R, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [List.flatMap_cons]
    have U := cutTops_under sur k q.2.1 q.2.2.1 q.2.2.2
    have hq : (reqTops sur k q).Pairwise TApart := by
      by_cases h0 : q.2.2.1 = 0
      · show (cutTops sur k q.2.1 q.2.2.1 q.2.2.2).Pairwise TApart
        rw [U.1 h0]; exact List.Pairwise.nil
      · exact (U.2 (by omega)).2
    refine List.pairwise_append.2 ⟨hq, reqs_apart sur k R h2, fun a ha b hb => ?_⟩
    obtain ⟨q', hq', hb'⟩ := List.mem_flatMap.1 hb
    have U' := cutTops_under sur k q'.2.1 q'.2.2.1 q'.2.2.2
    have n0 : q.2.2.1 ≠ 0 := fun h0 => by
      have ha' : a ∈ cutTops sur k q.2.1 q.2.2.1 q.2.2.2 := ha
      rw [U.1 h0] at ha'; cases ha'
    have n0' : q'.2.2.1 ≠ 0 := fun h0 => by
      have hb'' : b ∈ cutTops sur k q'.2.1 q'.2.2.1 q'.2.2.2 := hb'
      rw [U'.1 h0] at hb''; cases hb''
    have ua : under q.2.2.1 a.1 := (U.2 (by omega)).1 a ha
    have ub : under q'.2.2.1 b.1 := (U'.2 (by omega)).1 b hb'
    have hA : ¬ under q.2.2.1 q'.2.2.1 ∧ ¬ under q'.2.2.1 q.2.2.1 := by
      rcases h1 q' hq' with h | h | h
      · exact absurd h n0
      · exact absurd h n0'
      · exact h
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · rcases under_comp (by omega) (by omega) b.1 (under_trans ua hu) ub with h | h
      · exact hA.1 h
      · exact hA.2 h
    · rcases under_comp (by omega) (by omega) a.1 ua (under_trans ub hu) with h | h
      · exact hA.1 h
      · exact hA.2 h

/-! ## 3. (COVER) of two lists of parts -/

theorem coverAtS_eq (L : List (Nat × Need)) (d : List Nat) (n : Need) (a : Nat) :
    coverAtS L d n a = match L.lookup a with
      | some t => coversS n t
      | Option.none => match n with
        | Need.this r => !d.contains r
        | Need.both r _ _ => !d.contains r
        | Need.none => true
        | Need.lax _ _ _ _ => true
        | Need.pair h t => coverAtS L d h (Hoon.pegF a 2) && coverAtS L d t (Hoon.pegF a 3) := by
  cases n <;> rw [coverAtS] <;> cases List.lookup a L <;> rfl

theorem not_contains_app {d1 d2 : List Nat} {r : Nat} (h1 : (!d1.contains r) = true) (h2 : (!d2.contains r) = true) :
    (!(d1 ++ d2).contains r) = true := by
  simp only [Bool.not_eq_true', List.contains_eq_mem, List.mem_append, decide_eq_false_iff_not] at h1 h2 ⊢
  exact fun h => h.elim h1 h2

/-- **(COVER) of two lists of parts is (COVER) of both together.** -/
theorem coverAtS_app (L1 L2 : List (Nat × Need)) (d1 d2 : List Nat) : ∀ (n : Need) (a : Nat),
    coverAtS L1 d1 n a = true → coverAtS L2 d2 n a = true → coverAtS (L2 ++ L1) (d1 ++ d2) n a = true := by
  intro n
  induction n with
  | none =>
    intro a h1 h2
    rw [coverAtS_eq] at h1 h2 ⊢
    rw [List.lookup_append]
    cases e2 : L2.lookup a <;> cases e1 : L1.lookup a <;> simp only [e1, e2, Option.or] at h1 h2 ⊢ <;>
      first | exact h1 | exact h2 | rfl
  | lax _ _ _ _ _ _ =>
    intro a h1 h2
    rw [coverAtS_eq] at h1 h2 ⊢
    rw [List.lookup_append]
    cases e2 : L2.lookup a <;> cases e1 : L1.lookup a <;> simp only [e1, e2, Option.or] at h1 h2 ⊢ <;>
      first | exact h1 | exact h2 | rfl
  | this r =>
    intro a h1 h2
    rw [coverAtS_eq] at h1 h2 ⊢
    rw [List.lookup_append]
    cases e2 : L2.lookup a <;> cases e1 : L1.lookup a <;> simp only [e1, e2, Option.or] at h1 h2 ⊢ <;>
      first | exact not_contains_app h1 h2 | exact h1 | exact h2
  | both r h t _ _ =>
    intro a h1 h2
    rw [coverAtS_eq] at h1 h2 ⊢
    rw [List.lookup_append]
    cases e2 : L2.lookup a <;> cases e1 : L1.lookup a <;> simp only [e1, e2, Option.or] at h1 h2 ⊢ <;>
      first | exact not_contains_app h1 h2 | exact h1 | exact h2
  | pair h t ih1 ih2 =>
    intro a h1 h2
    rw [coverAtS_eq] at h1 h2 ⊢
    rw [List.lookup_append]
    cases e2 : L2.lookup a <;> cases e1 : L1.lookup a <;> simp only [e1, e2, Option.or] at h1 h2 ⊢
    · simp only [Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨ih1 _ h1.1 h2.1, ih2 _ h1.2 h2.2⟩
    · exact h1
    · exact h2
    · exact h2

theorem coverAtS_nil : ∀ (n : Need) (a : Nat), coverAtS [] [] n a = true := by
  intro n
  induction n with
  | none => intro a; rw [coverAtS_eq]; rfl
  | lax _ _ _ _ _ _ => intro a; rw [coverAtS_eq]; rfl
  | this r => intro a; rw [coverAtS_eq]; rfl
  | both r h t _ _ => intro a; rw [coverAtS_eq]; rfl
  | pair h t ih1 ih2 =>
    intro a
    rw [coverAtS_eq]
    show (coverAtS [] [] h (Hoon.pegF a 2) && coverAtS [] [] t (Hoon.pegF a 3)) = true
    rw [ih1, ih2]; rfl

theorem triesRegs_append (L1 L2 : List (Nat × Need)) : triesRegs (L1 ++ L2) = triesRegs L1 ++ triesRegs L2 := by
  unfold triesRegs
  rw [List.filterMap_append, List.map_append, List.flatten_append]

/-- (COVER) of the parts of each request alone is (COVER) of the parts of all. -/
theorem reqs_cover (sur : NeedOrd) (k : Sock) (n : Need) (a : Nat) : ∀ (R : List (Nat × Need × Nat × Nat)),
    (∀ q ∈ R, coverAtS (reqTops sur k q).reverse (triesRegs (reqTops sur k q)) n a = true) →
    coverAtS (R.flatMap (reqTops sur k)).reverse (triesRegs (R.flatMap (reqTops sur k))) n a = true
  | [], _ => coverAtS_nil n a
  | q :: R, h => by
    rw [List.flatMap_cons, List.reverse_append, triesRegs_append]
    exact coverAtS_app _ _ _ _ n a (h q List.mem_cons_self)
      (reqs_cover sur k n a R fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

/-- The registers of the needs of the tries of the tops are those of their parts. -/
theorem tries_regs_eq : ∀ (tops : List (Nat × Nat × Need)),
    ((softTriesP tops).map fun (_, _, n) => flattenNeed n).flatten =
      triesRegs (tops.map fun t => (t.1, t.2.2))
  | [] => rfl
  | (q, r, ned) :: rest => by
    have ih := tries_regs_eq rest
    rw [softTriesP_eq] at ih ⊢
    unfold triesRegs at ih ⊢
    cases ned with
    | none => exact ih
    | this d => exact ih
    | lax a b c d => exact ih
    | pair a b => exact congrArg (flattenNeed (Need.pair a b) ++ ·) ih
    | both d a b => exact congrArg (flattenNeed (Need.pair a b) ++ ·) ih

theorem topTryS_need {t t0 : Nat × Nat × Need} (h : topTryS t = some t0) : tryNeed t.2.2 = some t0.2.2 := by
  obtain ⟨q, r, ned⟩ := t
  unfold topTryS at h
  cases ned with
  | none => cases h
  | this d => cases h
  | lax a b c d => cases h
  | pair a b => have e := Option.some.inj h; subst e; rfl
  | both d a b => have e := Option.some.inj h; subst e; rfl

/-! ## 4. The three facts of the recorded requests, and (TRIES-ANY-RE) from them -/

/-- (COVER) of the parts of one request alone, against the need `ned` of the callee. -/
def ReqCov (e : SoftCall) (q : Nat × Need × Nat × Nat) : Prop :=
  coverAtS (reqTops e.sur e.b.less q).reverse (triesRegs (reqTops e.sur e.b.less q)) e.ned 1 = true

/-- No op of the body of the block of the bond names a register of the need of a try of the request. -/
def ReqFree (s : GenSf TM) (o : Nat) (e : SoftCall) (q : Nat × Need × Nat × Nat) : Prop :=
  ∀ bO, HoonMap.get s.g.blocks o = some bO → ∀ p ∈ bO.body, ∀ x ∈ Opt.poleRegs p,
    x ∉ triesRegs (reqTops e.sur e.b.less q)

/-- **The three facts of the recorded requests of an open call** that (TRIES-ANY-RE) is made of. -/
structure ReqsOK (s : GenSf TM) (o : Nat) (e : SoftCall) : Prop where
  nodes : e.req.Pairwise fun a b => NApart a.2.2.1 b.2.2.1
  cov : ∀ q ∈ e.req, ReqCov e q
  free : ∀ q ∈ e.req, ReqFree s o e q

theorem mem_triesRegs {L : List (Nat × Need)} {x : Nat} :
    x ∈ triesRegs L ↔ ∃ p ∈ L, ∃ n, tryNeed p.2 = some n ∧ x ∈ flattenNeed n := by
  unfold triesRegs
  constructor
  · intro h
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 h
    obtain ⟨n, hn, e⟩ := List.mem_map.1 hl
    obtain ⟨p, hp, e2⟩ := List.mem_filterMap.1 hn
    exact ⟨p, hp, n, e2, by rw [e]; exact hx⟩
  · rintro ⟨p, hp, n, e, hx⟩
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨n, List.mem_filterMap.2 ⟨p, hp, e⟩, rfl⟩, hx⟩

/-- **(TRIES-ANY-RE) from the three facts**, for the cuts at any `gen`. -/
theorem ReqsOK.tries {s : GenSf TM} {o : Nat} {e : SoftCall} (H : ReqsOK s o e) : TriesAt s o e := by
  intro g0 _ _ axs opsC topsC g1 _ hcut _
  have hT := softCutsM_tops axs e.sur e.b.less e.req.reverse [] [] ([], []) g0 g1 opsC topsC hcut
  rw [show (([] : List (Nat × Nat × Need)).map fun t => (t.1, t.2.2)) = [] from rfl, List.nil_append] at hT
  refine ⟨fun bO hb p hp x hx t ht hxt => ?_, ?_, fun t ht t' ht' hu => ?_⟩
  · rw [softTriesP_eq] at ht
    obtain ⟨top, htop, e1⟩ := List.mem_filterMap.1 ht
    have hm : (top.1, top.2.2) ∈ (topsC.map fun t => (t.1, t.2.2)) := List.mem_map.2 ⟨top, htop, rfl⟩
    rw [hT] at hm
    obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.1 hm
    exact H.free q (List.mem_reverse.1 hq) bO hb p hp x hx
      (mem_triesRegs.2 ⟨_, hmq, _, topTryS_need e1, hxt⟩)
  · rw [tries_regs_eq, hT]
    exact reqs_cover e.sur e.b.less e.ned 1 e.req.reverse fun q hq => H.cov q (List.mem_reverse.1 hq)
  · have hP : (e.req.reverse.flatMap (reqTops e.sur e.b.less)).Pairwise TApart :=
      reqs_apart e.sur e.b.less e.req.reverse
        (List.pairwise_reverse.2 (H.nodes.imp fun h => NApart.symm h))
    rw [← hT, List.pairwise_map] at hP
    apply Classical.byContradiction
    intro hne
    exact (pairwise_sym_mem (fun a b (h : TApart (a.1, a.2.2) (b.1, b.2.2)) => h.symm) hP t ht t' ht' hne).1 hu

/-! ## 5. The step per ask -/

/-- **The three facts behind an ask**: the request `q` put in front of the recorded requests of the call `c` at
`o` owes that its node is apart from the node of every recorded request, (COVER) of its parts alone, and that
no op of the body of the bond names a register of the need of one of its tries. -/
theorem ReqsOK.ask {s : GenSf TM} {o : Nat} {c : SoftCall} {q : Nat × Need × Nat × Nat} (H : ReqsOK s o c)
    (hN : ∀ q' ∈ c.req, NApart q.2.2.1 q'.2.2.1) (hC : ReqCov c q) (hF : ReqFree s o c q) :
    ReqsOK (asked s o c q) o { c with req := q :: c.req } :=
  ⟨List.pairwise_cons.2 ⟨hN, H.nodes⟩,
    fun q' hq' => by
      rcases List.mem_cons.1 hq' with e | h
      · rw [e]; exact hC
      · exact H.cov q' h,
    fun q' hq' => by
      rcases List.mem_cons.1 hq' with e | h
      · rw [e]; exact hF
      · exact H.free q' h⟩

/-- The facts of an open call that is not asked are untouched by the ask. -/
theorem ReqsOK.other {s : GenSf TM} {o : Nat} {c : SoftCall} {q : Nat × Need × Nat × Nat} {o2 : Nat}
    {e2 : SoftCall} (H : ReqsOK s o2 e2) : ReqsOK (asked s o c q) o2 e2 :=
  ⟨H.nodes, H.cov, H.free⟩

/-- **`TriesAt` behind an ask**, from the three facts of the recorded requests and the three that the ask owes. -/
theorem triesAt_ask {s : GenSf TM} {o : Nat} {c : SoftCall} {q : Nat × Need × Nat × Nat} (H : ReqsOK s o c)
    (hN : ∀ q' ∈ c.req, NApart q.2.2.1 q'.2.2.1) (hC : ReqCov c q) (hF : ReqFree s o c q) :
    TriesAt (asked s o c q) o { c with req := q :: c.req } :=
  (H.ask hN hC hF).tries

/-- **`TriesAll` behind an ask**, from `TriesAll` before it, the three facts of the asked call and the three
that the ask owes. -/
theorem triesAll_asked {s : GenSf TM} {o : Nat} {c : SoftCall} {q : Nat × Need × Nat × Nat}
    (hT : TriesAll s) (hc : HoonMap.get s.soft o = some c) (H : ReqsOK s o c)
    (hN : ∀ q' ∈ c.req, NApart q.2.2.1 q'.2.2.1) (hC : ReqCov c q) (hF : ReqFree s o c q) :
    TriesAll (asked s o c q) :=
  triesAll_ask hT hc (triesAt_ask H hN hC hF)

/-! ## 6. The node of a request made at a soft label

`+soft-ask` at a label whose part is (`node`, `pre`) records the request with the node and prefix
`softRel node pre x`, `x` the axis of the asked part in the noun of the label.  Three facts of that node, from
the text of `+soft-rel` alone: it is 0 or a part of the node of the label (`softRel_under`); so it is apart
from every node that the node of the label is apart from (`softRel_apart_of`); and the nodes of two asks at
axes none of which holds the other are apart (`softRel_apart`). -/

/-- `+soft-rel` gives a value only at axes that are no 0, when the node is no 0. -/
theorem softRel_pos {node pre x : Nat} {np : Nat × Nat} (hn : node ≠ 0) (h : softRel node pre x = some np) :
    1 ≤ pre ∧ 1 ≤ x := by
  unfold softRel at h
  rw [if_neg hn] at h
  refine ⟨?_, ?_⟩
  · apply Classical.byContradiction
    intro hc
    rw [gep_crash'.2 (Or.inr (by omega))] at h
    cases h
  · apply Classical.byContradiction
    intro hc
    rw [gep_crash'.2 (Or.inl (by omega))] at h
    cases h

/-- The three cases of `+soft-rel` at a node that is no 0: the asked part holds the node; it is inside the
node; it is beside the node. -/
theorem softRel_cases {node pre x n' p' : Nat} (hn : node ≠ 0) (h : softRel node pre x = some (n', p')) :
    (under x pre ∧ n' = node) ∨ (∃ y, 1 ≤ y ∧ x = Hoon.pegF pre y ∧ n' = Hoon.pegF node y) ∨
      (¬ under x pre ∧ ¬ under pre x ∧ n' = 0) := by
  obtain ⟨hp, hx⟩ := softRel_pos hn h
  unfold softRel at h
  rw [if_neg hn] at h
  by_cases u1 : under x pre
  · obtain ⟨d, hd, e⟩ := u1
    rw [gep_under hx hd e] at h
    have hu : under x pre := ⟨d, hd, e⟩
    have h' : (some (node, d) : Option (Nat × Nat)) = some (n', p') := h
    cases h'
    exact Or.inl ⟨hu, rfl⟩
  · rw [gep_not_under hx hp u1] at h
    by_cases u2 : under pre x
    · obtain ⟨y, hy, e⟩ := u2
      rw [gep_under hp hy e] at h
      have h' : (some (Hoon.pegF node y, 1) : Option (Nat × Nat)) = some (n', p') := h
      cases h'
      exact Or.inr (Or.inl ⟨y, hy, e, rfl⟩)
    · rw [gep_not_under hp hx u2] at h
      have h' : (some (0, 1) : Option (Nat × Nat)) = some (n', p') := h
      cases h'
      exact Or.inr (Or.inr ⟨u1, u2, rfl⟩)

/-- At the node 0 every request has the node 0. -/
theorem softRel_zero {pre x n' p' : Nat} (h : softRel 0 pre x = some (n', p')) : n' = 0 := by
  unfold softRel at h
  rw [if_pos rfl] at h
  cases h; rfl

/-- **The node of a request is 0 or a part of the node of its label.** -/
theorem softRel_under {node pre x n' p' : Nat} (h : softRel node pre x = some (n', p')) :
    n' = 0 ∨ under node n' := by
  by_cases hn : node = 0
  · subst hn; exact Or.inl (softRel_zero h)
  · rcases softRel_cases hn h with ⟨_, e⟩ | ⟨y, hy, _, e⟩ | ⟨_, _, e⟩
    · rw [e]; exact Or.inr (under_refl node)
    · exact Or.inr ⟨y, hy, e⟩
    · exact Or.inl e

/-- **A node that is apart from the node of a label is apart from the node of every request made at it.** -/
theorem softRel_apart_of {node pre x n' p' m : Nat} (h : softRel node pre x = some (n', p'))
    (hm : NApart node m) : NApart n' m := by
  rcases softRel_under h with e | hu
  · exact Or.inl e
  · by_cases m0 : m = 0
    · exact Or.inr (Or.inl m0)
    · by_cases hn : node = 0
      · subst hn; exact Or.inl (softRel_zero h)
      · have hA : ¬ under node m ∧ ¬ under m node := by
          rcases hm with h1 | h1 | h1
          · exact absurd h1 hn
          · exact absurd h1 m0
          · exact h1
        refine Or.inr (Or.inr ⟨fun hc => hA.1 (under_trans hu hc), fun hc => ?_⟩)
        rcases under_comp (by omega) (by omega) n' hc hu with h1 | h1
        · exact hA.2 h1
        · exact hA.1 h1

/-- **The nodes of two requests made at one label, at axes none of which holds the other, are apart.** -/
theorem softRel_apart {node pre x1 x2 n1 p1 n2 p2 : Nat} (h1 : softRel node pre x1 = some (n1, p1))
    (h2 : softRel node pre x2 = some (n2, p2)) (hx : ¬ under x1 x2 ∧ ¬ under x2 x1) : NApart n1 n2 := by
  by_cases hn : node = 0
  · subst hn; exact Or.inl (softRel_zero h1)
  · obtain ⟨hp, hx1⟩ := softRel_pos hn h1
    obtain ⟨_, hx2⟩ := softRel_pos hn h2
    have hnode : 1 ≤ node := by omega
    have key : ∀ {xa xb ya yb : Nat}, 1 ≤ ya → 1 ≤ yb → xa = Hoon.pegF pre ya → xb = Hoon.pegF pre yb →
        under (Hoon.pegF node ya) (Hoon.pegF node yb) → under xa xb := by
      intro xa xb ya yb hya hyb ea eb hu
      obtain ⟨r, hr, e⟩ := hu
      rw [mpeg_assoc node hya r hr] at e
      have hy : yb = Hoon.pegF ya r :=
        mpeg_inj hnode yb hyb (Hoon.pegF ya r) (by have := zpeg_ge ya r hr; omega) e
      exact ⟨r, hr, by rw [eb, hy, ea, mpeg_assoc pre hya r hr]⟩
    rcases softRel_cases hn h1 with ⟨u1, e1⟩ | ⟨y1, hy1, ex1, e1⟩ | ⟨_, _, e1⟩
    · rcases softRel_cases hn h2 with ⟨u2, _⟩ | ⟨y2, hy2, ex2, _⟩ | ⟨_, _, e2⟩
      · rcases under_comp hx1 hx2 pre u1 u2 with h | h
        · exact absurd h hx.1
        · exact absurd h hx.2
      · exact absurd (under_trans u1 ⟨y2, hy2, ex2⟩) hx.1
      · exact Or.inr (Or.inl e2)
    · rcases softRel_cases hn h2 with ⟨u2, _⟩ | ⟨y2, hy2, ex2, e2⟩ | ⟨_, _, e2⟩
      · exact absurd (under_trans u2 ⟨y1, hy1, ex1⟩) hx.2
      · rw [e1, e2]
        exact Or.inr (Or.inr ⟨fun hc => hx.1 (key hy1 hy2 ex1 ex2 hc), fun hc => hx.2 (key hy2 hy1 ex2 ex1 hc)⟩)
      · exact Or.inr (Or.inl e2)
    · exact Or.inl e1

/-! ## 7. The step on the model's text -/

/-- The three facts of every open call. -/
def ReqsAll (s : GenSf TM) : Prop := ∀ o e, HoonMap.get s.soft o = some e → ReqsOK s o e

theorem ReqsAll.tries {s : GenSf TM} (H : ReqsAll s) : TriesAll s := fun o e he => (H o e he).tries

/-- **The three facts behind `+soft-ask`** (`softAsk`, Hoon line 5397), when not dropping.  What the ask owes,
with `p` the part of its label and `c` the call of the label: the node of the label is apart from the node of
every recorded request of `c` (so the node of the new request is, `softRel_apart_of`); (COVER) of the parts of
the new request alone; and no op of the body of the bond names a register of the need of one of its tries. -/
theorem reqsAll_softAsk {s s' : GenSf TM} {l src x : Nat} {ned : Need}
    (h : softAsk l src ned x s = some ((), s')) (hd : s.g.drop = false) (H : ReqsAll s)
    (hH : ∀ p node pre c, HoonMap.get s.sofp l = some p → softRel p.node p.pre x = some (node, pre) →
      HoonMap.get s.soft p.o = some c →
      (∀ q' ∈ c.req, NApart node q'.2.2.1) ∧ ReqCov c (src, ned, node, pre) ∧
        ReqFree s p.o c (src, ned, node, pre)) : ReqsAll s' := by
  obtain ⟨p, node, pre, c, hp, hr, hc, e⟩ := softAsk_some h hd
  obtain ⟨hN, hC, hF⟩ := hH p node pre c hp hr hc
  subst e
  intro o2 e2 h2
  rcases asked_old (q := (src, ned, node, pre)) hc h2 with ⟨e1, e2'⟩ | ⟨_, h2'⟩
  · rw [e1, e2']; exact (H p.o c hc).ask hN hC hF
  · exact ReqsOK.other (o := p.o) (c := c) (q := (src, ned, node, pre)) (H o2 e2 h2')

/-- The same with the fact of the node stated of the label: the node of the label is apart from the node of
every recorded request of its call. -/
theorem reqsAll_softAsk_lab {s s' : GenSf TM} {l src x : Nat} {ned : Need}
    (h : softAsk l src ned x s = some ((), s')) (hd : s.g.drop = false) (H : ReqsAll s)
    (hH : ∀ p node pre c, HoonMap.get s.sofp l = some p → softRel p.node p.pre x = some (node, pre) →
      HoonMap.get s.soft p.o = some c →
      (∀ q' ∈ c.req, NApart p.node q'.2.2.1) ∧ ReqCov c (src, ned, node, pre) ∧
        ReqFree s p.o c (src, ned, node, pre)) : ReqsAll s' :=
  reqsAll_softAsk h hd H fun p node pre c hp hr hc =>
    ⟨fun q' hq' => softRel_apart_of hr ((hH p node pre c hp hr hc).1 q' hq'), (hH p node pre c hp hr hc).2⟩

/-! ## 8. What a step that is no ask owes

`nodes` and `cov` read the record of the call alone.  `free` reads the body of the block of the bond: a step
keeps it when every op that it adds to that block names no register of the need of a try, and a register of
the need of a try is a register of the need of the request (`triesRegs_sub`). -/

/-- A call with no recorded request has the three facts. -/
theorem ReqsOK.nil {s : GenSf TM} {o : Nat} {e : SoftCall} (h : e.req = []) : ReqsOK s o e :=
  ⟨(by rw [h]; exact List.Pairwise.nil), fun q hq => (by rw [h] at hq; cases hq),
    fun q hq => (by rw [h] at hq; cases hq)⟩

/-- **The three facts behind a step that keeps the record of the call**: every op of the body of the block of
the bond behind the step was there, or names no register of the need of a try of a recorded request. -/
theorem ReqsOK.frame {s s' : GenSf TM} {o : Nat} {e : SoftCall} (H : ReqsOK s o e)
    (hb : ∀ bO', HoonMap.get s'.g.blocks o = some bO' → ∃ bO, HoonMap.get s.g.blocks o = some bO ∧
      ∀ p ∈ bO'.body, p ∈ bO.body ∨
        ∀ x ∈ Opt.poleRegs p, ∀ q ∈ e.req, x ∉ triesRegs (reqTops e.sur e.b.less q)) : ReqsOK s' o e :=
  ⟨H.nodes, H.cov, fun q hq bO' hb' p hp x hx => by
    obtain ⟨bO, h1, h2⟩ := hb bO' hb'
    rcases h2 p hp with h | h
    · exact H.free q hq bO h1 p h x hx
    · exact h x hx q hq⟩

/-- The registers of the parts handed on for a need are registers of the need. -/
theorem cutTops_regs (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (node pre : Nat),
    ∀ p ∈ cutTops sur k ned node pre, ∀ x ∈ flattenNeed p.2, x ∈ flattenNeed ned
  | Need.none, node, pre => fun p hp => by rw [cutTops] at hp; cases hp
  | Need.lax _ _ _ _, node, pre => fun p hp => by rw [cutTops] at hp; cases hp
  | Need.this r, node, pre => fun p hp x hx => by
    rw [cutTops] at hp
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hp
      rw [List.mem_singleton.1 hp] at hx; exact hx
    · rw [if_neg htop] at hp; cases hp
  | Need.pair h t, node, pre => fun p hp x hx => by
    rw [cutTops] at hp
    by_cases htop : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · rw [if_pos htop] at hp
      rw [List.mem_singleton.1 hp] at hx; exact hx
    · rw [if_neg htop] at hp
      show x ∈ flattenNeed h ++ flattenNeed t
      rcases List.mem_append.1 hp with h1 | h1
      · exact List.mem_append_left _ (cutTops_regs sur k h _ _ p h1 x hx)
      · exact List.mem_append_right _ (cutTops_regs sur k t _ _ p h1 x hx)
  | Need.both r h t, node, pre => fun p hp x hx => by
    rw [cutTops] at hp
    by_cases htop : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k = some false
    · rw [if_pos htop] at hp
      rw [List.mem_singleton.1 hp] at hx; exact hx
    · rw [if_neg htop] at hp
      show x ∈ r :: (flattenNeed h ++ flattenNeed t)
      refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.1 hp with h1 | h1
      · exact List.mem_append_left _ (cutTops_regs sur k h _ _ p h1 x hx)
      · exact List.mem_append_right _ (cutTops_regs sur k t _ _ p h1 x hx)

theorem tryNeed_sub {n n' : Need} (h : tryNeed n = some n') : ∀ x ∈ flattenNeed n', x ∈ flattenNeed n := by
  cases n with
  | none => cases h
  | this d => cases h
  | lax a b c d => cases h
  | pair a b => have e := Option.some.inj h; subst e; exact fun x hx => hx
  | both d a b =>
    have e := Option.some.inj h
    subst e
    exact fun x hx => List.mem_cons_of_mem _ hx

/-- **A register of the need of a try of a request is a register of the need of the request.** -/
theorem triesRegs_sub (sur : NeedOrd) (k : Sock) (q : Nat × Need × Nat × Nat) {x : Nat}
    (h : x ∈ triesRegs (reqTops sur k q)) : x ∈ flattenNeed q.2.1 := by
  obtain ⟨p, hp, n, e, hx⟩ := mem_triesRegs.1 h
  exact cutTops_regs sur k q.2.1 q.2.2.1 q.2.2.2 p hp x (tryNeed_sub e x hx)

/-- The three facts behind a step that keeps the record of the call and adds to the body of the block of the
bond only ops that name no register of the need of a recorded request. -/
theorem ReqsOK.frame_rec {s s' : GenSf TM} {o : Nat} {e : SoftCall} (H : ReqsOK s o e)
    (hb : ∀ bO', HoonMap.get s'.g.blocks o = some bO' → ∃ bO, HoonMap.get s.g.blocks o = some bO ∧
      ∀ p ∈ bO'.body, p ∈ bO.body ∨ ∀ x ∈ Opt.poleRegs p, ∀ q ∈ e.req, x ∉ flattenNeed q.2.1) :
    ReqsOK s' o e :=
  H.frame fun bO' hb' => by
    obtain ⟨bO, h1, h2⟩ := hb bO' hb'
    exact ⟨bO, h1, fun p hp => (h2 p hp).imp id fun h x hx q hq hc =>
      h x hx q hq (triesRegs_sub e.sur e.b.less q hc)⟩

end Formalization.SkaModel.RunSpec
