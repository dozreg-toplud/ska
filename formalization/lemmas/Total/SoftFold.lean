import lemmas.Total.FinishMid
import lemmas.Total.TermSoft
import lemmas.RunS.RunSoftPre
import lemmas.Ska.ExecPath

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+soft-done` as a fold of one step (track TOT, run twenty-three, task 2)

`SoftMid` (`FinishMid.lean`) speaks of the whole of `+soft-done`.  This file cuts it at the calls.

* `SoftPre`: at the state behind `+coerce-lazy` of a compile by arguments, the invariant of the open calls of the
  track of the walk (`PreR`, `lemmas/RunS/RunSoftPre.lean`) and (TRIES-ANY-RE) hold.  It is NOT proved here and
  not ours: its owner is the finish track's `walk_s3` (`lemmas/Fin/FinPre.lean`), which gives it from the entry
  invariant of the walk at s1 (`WalkIn`, owed by the track of the walk) and the checked walk not failing.
* `SoftStepN`: ONE `softEmit` of an open call, from a state of `AllOK` with no soft label whose view (the ops of
  the requests of the open calls at the end of their head blocks, `reqOps`) has `MidN`, leaves the view of the
  calls still open with `MidN`.
* `softMid_of_step : SoftPre → SoftStepN → SoftMid`: the fold (`AllOK` is carried by `allOK_hyb` of the track of
  the walk).
* `reqOps_some`, `reqOps_none`, `reqOps_del`: the ops of the view at a block, where two open calls share no head
  block (`Extra.disj`).
* `softStep_noreq`: the step of a call without a recorded request (`softEmit` does nothing).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)

/-! ## The ops of the view at one block -/

/-- The ops of the requests of one open call: a cell test of every source, then the fill of the registers of every
need. -/
def reqOne (e : SoftCall) : List Pole :=
  (e.req.map fun q => Pole.cel q.1) ++ e.req.flatMap fun q => fillOps (flattenNeed q.2.1)

theorem filter_one {α : Type} (key : α → Nat) (p : α → Bool) : ∀ (l : List α),
    l.Pairwise (fun a b => key a ≠ key b) → ∀ a ∈ l, p a = true → (∀ b ∈ l, p b = true → key b = key a) →
    l.filter p = [a] := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons c rest ih =>
    intro hp a ha hpa hall
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 ha with rfl | har
    · rw [List.filter_cons_of_pos hpa]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro b hb hpb
      exact h1 b hb (hall b (List.mem_cons_of_mem _ hb) hpb).symm
    · have hc : p c = false := by
        cases hpc : p c with
        | false => rfl
        | true => exact absurd (hall c List.mem_cons_self hpc) (h1 a har)
      rw [List.filter_cons_of_neg (by rw [hc]; exact Bool.false_ne_true)]
      exact ih h2 a har hpa fun b hb hpb => hall b (List.mem_cons_of_mem _ hb) hpb

/-- Two open calls share no head block. -/
def HeadInj (sf : TM SoftCall) : Prop :=
  ∀ x e x' e', HoonMap.get sf x = some e → HoonMap.get sf x' = some e' → e.head = e'.head → x = x'

theorem reqOps_some {sf : TM SoftCall} (hinj : HeadInj sf) {x : Nat} {e : SoftCall}
    (h : HoonMap.get sf x = some e) : reqOps sf e.head = reqOne e := by
  have hL : ((TreapMap.tap sf).filter fun p => p.2.head == e.head) = [(x, e)] := by
    refine filter_one (fun p : Nat × SoftCall => p.1) _ _ ((TreapMap.tap_pairwise sf).imp fun h => h.1) (x, e)
      ((TreapMap.mem_tap sf x e).2 h) (by simp) ?_
    intro b hb hpb
    obtain ⟨y, e'⟩ := b
    have hy := (TreapMap.mem_tap sf y e').1 hb
    exact hinj y e' x e hy h (by simpa using hpb)
  unfold reqOps reqOne
  rw [hL]
  simp

theorem reqOps_none {sf : TM SoftCall} {k : Nat} (h : ∀ x e, HoonMap.get sf x = some e → e.head ≠ k) :
    reqOps sf k = [] := by
  have hL : ((TreapMap.tap sf).filter fun p => p.2.head == k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb hpb
    obtain ⟨y, e'⟩ := b
    exact h y e' ((TreapMap.mem_tap sf y e').1 hb) (by simpa using hpb)
  unfold reqOps
  rw [hL]
  rfl

theorem headInj_del {sf : TM SoftCall} (hinj : HeadInj sf) (o : Nat) : HeadInj (HoonMap.del sf o) := by
  intro x e x' e' h h'
  rw [HoonMap.get_del] at h h'
  split at h
  · cases h
  · split at h'
    · cases h'
    · exact hinj x e x' e' h h'

/-- **The view behind one closed call**: the ops of its requests are gone from its head block, the other blocks
keep theirs. -/
theorem reqOps_del {sf : TM SoftCall} (hinj : HeadInj sf) {o : Nat} {e : SoftCall}
    (h : HoonMap.get sf o = some e) (k : Nat) :
    reqOps (HoonMap.del sf o) k = if k = e.head then [] else reqOps sf k := by
  by_cases hk : k = e.head
  · rw [if_pos hk]
    refine reqOps_none fun x e' hx hh => ?_
    rw [HoonMap.get_del] at hx
    split at hx
    · cases hx
    · rename_i hxo
      exact hxo (hinj x e' o e hx h (hh.trans hk))
  · rw [if_neg hk]
    by_cases hex : ∃ x e', HoonMap.get sf x = some e' ∧ e'.head = k
    · obtain ⟨x, e', hx, rfl⟩ := hex
      have hxo : x ≠ o := by
        intro hxo
        rw [hxo, h] at hx
        cases hx
        exact hk rfl
      rw [reqOps_some hinj hx, reqOps_some (headInj_del hinj o) (by rw [HoonMap.get_del, if_neg hxo]; exact hx)]
    · rw [reqOps_none fun x e' hx hh => hex ⟨x, e', hx, hh⟩]
      refine reqOps_none fun x e' hx hh => ?_
      rw [HoonMap.get_del] at hx
      split at hx
      · cases hx
      · exact hex ⟨x, e', hx, hh⟩

theorem reqOps_noCall {sf : TM SoftCall} (h : ∀ x, HoonMap.get sf x = none) : reqOps sf = fun _ => [] := by
  funext k
  refine reqOps_none fun x e hx => ?_
  rw [h x] at hx
  cases hx

/-- Two open calls of a state of the invariant share no head block. -/
theorem headInj_of {need : Bell → Option NeedOrd} {s : GenSf TM} (hA : AllOK need s) : HeadInj s.soft := by
  intro x e x' e' h h' hh
  refine Classical.byContradiction fun hne => ?_
  exact hA.ex.disj x e x' e' h h' hne e.head (by simp [ownL]) (by rw [hh]; simp [ownL])

/-! ## The statements -/

/-- **The invariant of the open calls at the state behind `+coerce-lazy`** (not ours: the finish track's
`walk_s3`, `lemmas/Fin/FinPre.lean`, gives it from the entry invariant of the walk at s1 and the checked walk
not failing).  Since run twenty-four with the third conjunct of `walk_s3`: `StartOK` of every open call at the
entry jump (the entry is no block of a bond and no `last`, and the epilogue of a deferred `%mean` is not reached
from it without passing the block of the bond, (EPI-DOM)). -/
def SoftPre : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM) (cape : Cape)
    (nedF : Need) (g2 : Comp.Gen TM) (s3 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 →
    collapseShapeS nex cape s1.g = some ((nedF, nex.laz, nex.th.there), g2) →
    coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) →
    ∃ P, PreR env.need s3 P ∧ TriesAll s3 ∧
      ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 nex.th.there)

/-- **One `softEmit`**: from a state of the invariant of the open calls with no soft label, whose view has
`MidN`, the code behind the `softEmit` of an open call has `MidN` in the view of the calls left open. -/
def SoftStepN : Prop :=
  ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (ent : Nat) (giv : List Nat) (o : Nat) (e : SoftCall)
    (g' : Comp.Gen TM),
    AllOK need s → (∀ l, HoonMap.get s.sofp l = none) → HoonMap.get s.soft o = some e →
    TermL s.g.blocks s.g.bo → (∀ x e', HoonMap.get s.soft x = some e' → StartOK s x e' (jmp0 ent)) →
    MidN s.g ent giv (reqOps s.soft) → softEmit o e s.g = some ((), g') →
    MidN g' ent giv (reqOps (HoonMap.del s.soft o))

/-! ## The fold -/

theorem softDoneL_mid (hS : SoftStepN) {need : Bell → Option NeedOrd} (ent : Nat) (giv : List Nat) :
    ∀ (l : List (Nat × SoftCall)) (s : GenSf TM) (gF : Comp.Gen TM),
    AllOK need s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → TermL s.g.blocks s.g.bo →
    (∀ x ∈ l, SoftEnt False s.g (fun _ => 0) x.2) →
    (∀ x e, HoonMap.get s.soft x = some e → StartOK s x e (jmp0 ent)) → MidN s.g ent giv (reqOps s.soft) →
    softDoneL softEmit l s.g = some ((), gF) → MidN gF ent giv (fun _ => []) := by
  intro l
  induction l with
  | nil =>
    intro s gF hA _ _ hmem _ _ _ hM hD
    have hD' : some ((), s.g) = some ((), gF) := hD
    cases hD'
    rw [reqOps_noCall (sf := s.soft) fun x => by
      cases h : HoonMap.get s.soft x with
      | none => rfl
      | some e => exact absurd ((hmem x e).1 h) List.not_mem_nil] at hM
    exact hM
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s gF hA hnl hnd hmem hl hSE hst hM hD
    have hD' : (softEmit o e >>= fun _ => softDoneL softEmit rest) s.g = some ((), gF) := hD
    obtain ⟨⟨⟩, g1, e1, e2⟩ := bindC_some hD'
    have he := (hmem o e).2 List.mem_cons_self
    have hA1 : AllOK need (hyb s o g1) := allOK_hyb hA hnl he e1
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨B1, r1, I1⟩ := softEmit_inv (rk := False) (Q := fun _ => True) (r := fun _ => 0) e1 hM.live hl
      (fun h => h.elim) (hSE (o, e) List.mem_cons_self) (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
      (fun _ _ => trivial) (fun _ => trivial)
    obtain ⟨π, hW⟩ := softEmit_wok hA.sok he e1
    have H : HStep need s o e π g1 := ⟨hA, he, hnl, hW⟩
    have hlt : (jmp0 ent).there < s.g.bo := by
      obtain ⟨b, hb, -⟩ := hM.ent
      exact (hl.lab _ _ hb).2
    refine ih (hyb s o g1) gF hA1 hnl hnd'.2 (fun x e' => ⟨fun h => ?_, fun hx => ?_⟩) I1.loc
      (fun x hx => (by
        have E := (hSE x (List.mem_cons_of_mem _ hx)).lift I1 hl
        exact ⟨E.out, E.plain, E.last, fun h => h.elim⟩))
      (fun o2 e2 h2 => H.start (H.other h2).1 (H.other h2).2 hlt (hst o2 e2 (H.other h2).2))
      (hS need s ent giv o e g1 hA hnl he hl hst hM e1) e2
    · rw [hyb_soft] at h
      split at h
      · cases h
      · rename_i hxo
        rcases List.mem_cons.1 ((hmem x e').1 h) with h1 | h1
        · cases h1; exact absurd rfl hxo
        · exact h1
    · rw [hyb_soft, if_neg (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
      exact (hmem x e').2 (List.mem_cons_of_mem _ hx)

/-- **`SoftMid` from the invariant of the open calls at s3 and the step of one `softEmit`.** -/
theorem softMid_of_step (hP : SoftPre) (hS : SoftStepN) : SoftMid := by
  intro env code nm nex s1 cape nedF g2 s3 g3 hes hno hsof hh hc ha hrun hpre hcol hco hM hD
  obtain ⟨P, hR, hT, hst⟩ := hP env code nm nex s1 cape nedF g2 s3 hes hno hsof hh hc ha hrun hpre hcol hco
  obtain ⟨nex', s1', nedF', g2', bak, sur, hrun', -, hcol', -, -, -, -, -, -, -, hres⟩ :=
    memberRes_ret hsof hh hc ha cape (A 0)
  rw [hrun] at hrun'
  cases hrun'
  rw [hcol] at hcol'
  cases hcol'
  obtain ⟨-, T3, -, -⟩ := member_term hsof hh hc ha hres hco
  have hSE := member_softEnt hsof hh hc ha hres hco (rk := False) (rank := fun _ => 0) (fun h => h.elim)
  have hA : AllOK env.need ⟨s3.g, s3.soft, HoonMap.empty⟩ :=
    (hR.allOK hT).noLab fun l => HoonMap.get_empty l
  unfold Comp.softDone at hD
  rw [if_neg (by rw [hM.live]; exact Bool.false_ne_true)] at hD
  cases hl : softDoneL softEmit (TreapMap.tap s3.soft) s3.g with
  | none => rw [hl] at hD; cases hD
  | some p =>
    obtain ⟨⟨⟩, g⟩ := p
    rw [hl] at hD
    cases hD
    exact softDoneL_mid hS nex.th.there (flattenNeed nedF) (TreapMap.tap s3.soft)
      ⟨s3.g, s3.soft, HoonMap.empty⟩ g hA (fun x => HoonMap.get_empty x)
      (by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        exact (TreapMap.tap_pairwise s3.soft).imp fun h => h.1)
      (fun x e => (TreapMap.mem_tap s3.soft x e).symm) T3.loc hSE hst hM hl

/-! ## The step of a call without a recorded request -/

/-- `softEmit` of a call without a recorded request does nothing, and the view has no op of it. -/
theorem softStep_noreq {need : Bell → Option NeedOrd} {s : GenSf TM} {ent : Nat} {giv : List Nat} {o : Nat}
    {e : SoftCall} {g' : Comp.Gen TM} (hA : AllOK need s) (he : HoonMap.get s.soft o = some e) (hr : e.req = [])
    (hM : MidN s.g ent giv (reqOps s.soft)) (hE : softEmit o e s.g = some ((), g')) :
    MidN g' ent giv (reqOps (HoonMap.del s.soft o)) := by
  have hg : g' = s.g := by
    unfold softEmit at hE
    rw [if_pos hr] at hE
    have hE' : some ((), s.g) = some ((), g') := hE
    cases hE'
    rfl
  have hv : reqOps (HoonMap.del s.soft o) = reqOps s.soft := by
    funext k
    rw [reqOps_del (headInj_of hA) he]
    split
    · rename_i hk
      rw [hk, reqOps_some (headInj_of hA) he]
      simp [reqOne, hr]
    · rfl
  rw [hg, hv]
  exact hM

/-! ## The register census of one `softEmit` (run twenty-five)

`+soft-done` folds `softEmit` over the open calls.  `SoftStepN` (`SoftFold.lean`) says that one `softEmit` keeps
`MidN`.  The poison certificate behind `+soft-done` (`Opt.RumOK`, `lemmas/Opt/FlatFinish.lean`) needs one more
fact per step, which `MidN` does not carry: what the blocks WRITTEN by a step read.  This section states it, with no
name of `lemmas/Opt` in it, so that the files of the steps can prove it beside `MidN`.

* `CallLt N e`: the registers of the data of an open call (its need, `pro` of a call, the sources and the needs
  of its requests) are below `N`.  At the start of the fold it holds at `N = re-gen` (`StOK.soft`), and the data
  of a call do not change in the fold.
* `CenReg N0 lo Rm r`: a register a NEW op may read: below `N0` (the start of the fold) or at or above `lo`
  (`re-gen` in front of the step: made in this step), and no `rum` of the step.
* `Census g g' N0 Rm`: the census of a step from `g` to `g'`.  `Rm` is the set of the registers `rum` the step
  makes (the parameter of the join of a deferred `%mean`, `softEmitMean`; empty at the other kinds).
  (`keep`) a block stays a block with its parameters.  (`ops`) an op of a block behind is an op of a block in
  front (moved or copied), or new: then its real reads (`Path.poleReads`, the keyed `%hde` is none) and its
  `%mov` source are `CenReg`.  (`fin`), (`arg`): the same for the real reads of an end and for the arguments of
  a jump.  (`non`) a jump that passes `~` is a jump of a block in front, or its target has the one parameter
  `rum` of `Rm` (`plain → join`).
* `SoftCensus`: every `softEmit` has a census.  A THEOREM since 2026-12-23 (`softCensus`, `SoftRum.lean`): proved
  below at the calls without a request (`census_noreq`), and as the second conclusion of each step: `softStep_notry`
  (no try), `softStep_tail`, `softStep_call` (tries of the kinds 1 and 0) and `softStep_mean` (the deferred
  `%mean`, the one step with a register `rum`; helpers in `CensusR.lean`).
-/

/-- The registers of the data of an open call are below `N`. -/
def CallLt (N : Nat) (e : SoftCall) : Prop :=
  (∀ r ∈ flattenNeed e.ned, r < N) ∧ (e.kin = 0 → e.pro < N) ∧
    ∀ x ∈ e.req, x.1 < N ∧ ∀ r ∈ flattenNeed x.2.1, r < N

/-- A register a new op of a step may read: below the start of the fold or made in this step, and no `rum` of
the step. -/
def CenReg (N0 lo : Nat) (Rm : Nat → Prop) (r : Nat) : Prop := (r < N0 ∨ lo ≤ r) ∧ ¬ Rm r

/-- **The register census of a step from `g` to `g'`**, with `Rm` the registers `rum` the step makes. -/
structure Census (g g' : Comp.Gen TM) (N0 : Nat) (Rm : Nat → Prop) : Prop where
  /-- the step only allocates registers -/
  re : g.re ≤ g'.re
  /-- the step makes no proxy -/
  cond : g'.cond = g.cond
  /-- a `rum` of the step is made in the step -/
  rng : ∀ r, Rm r → g.re ≤ r ∧ r < g'.re
  /-- a block stays a block, with its parameters -/
  keep : ∀ k b0, HoonMap.get g.blocks k = some b0 → ∃ b, HoonMap.get g'.blocks k = some b ∧ b.par = b0.par
  /-- an op behind is an op in front, or its real reads and its `%mov` source are `CenReg` -/
  ops : ∀ k b p, HoonMap.get g'.blocks k = some b → p ∈ b.body →
    (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ p ∈ b0.body) ∨
    ((∀ r ∈ Path.poleReads (A 1) p, CenReg N0 g.re Rm r) ∧ ∀ sr d, p = Pole.mov sr d → CenReg N0 g.re Rm sr)
  /-- a real read of an end behind is one of an end in front, or `CenReg` -/
  fin : ∀ k b r, HoonMap.get g'.blocks k = some b → r ∈ Path.finReads b.fin →
    (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ r ∈ Path.finReads b0.fin) ∨ CenReg N0 g.re Rm r
  /-- an argument of a jump behind is one of a jump in front, or `CenReg` -/
  arg : ∀ k b j r, HoonMap.get g'.blocks k = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    (∃ k0 b0 j0, HoonMap.get g.blocks k0 = some b0 ∧ j0 ∈ getJmps b0.fin ∧ some r ∈ j0.args) ∨
    CenReg N0 g.re Rm r
  /-- a jump behind that passes `~` is a jump in front, or its target has the one parameter `rum` -/
  non : ∀ k b j, HoonMap.get g'.blocks k = some b → j ∈ getJmps b.fin → Option.none ∈ j.args →
    (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ j ∈ getJmps b0.fin) ∨
    ∃ bt rum, HoonMap.get g'.blocks j.there = some bt ∧ bt.par = [rum] ∧ Rm rum

/-- A step that changes nothing has the census, at the empty set. -/
theorem Census.refl (g : Comp.Gen TM) (N0 : Nat) : Census g g N0 (fun _ => False) where
  re := Nat.le_refl _
  cond := rfl
  rng := fun _ h => h.elim
  keep := fun k b0 h => ⟨b0, h, rfl⟩
  ops := fun k b p hb hp => Or.inl ⟨k, b, hb, hp⟩
  fin := fun k b r hb hr => Or.inl ⟨k, b, hb, hr⟩
  arg := fun k b j r hb hj hr => Or.inl ⟨k, b, j, hb, hj, hr⟩
  non := fun k b j hb hj _ => Or.inl ⟨k, b, hb, hj⟩

/-- **Every `softEmit` has a census** (NAMED; the hypotheses of `SoftStepN`, the start `N0` of the fold and the
bound of the data of the call). -/
def SoftCensus : Prop :=
  ∀ (need : Bell → Option NeedOrd) (s : GenSf TM) (ent : Nat) (giv : List Nat) (o : Nat) (e : SoftCall)
    (g' : Comp.Gen TM) (N0 : Nat),
    AllOK need s → (∀ l, HoonMap.get s.sofp l = none) → HoonMap.get s.soft o = some e →
    TermL s.g.blocks s.g.bo → (∀ x e', HoonMap.get s.soft x = some e' → StartOK s x e' (jmp0 ent)) →
    MidN s.g ent giv (reqOps s.soft) → N0 ≤ s.g.re → CallLt N0 e → softEmit o e s.g = some ((), g') →
    ∃ Rm, Census s.g g' N0 Rm

/-- The census at a call without a request: `softEmit` does nothing. -/
theorem census_noreq {o : Nat} {e : SoftCall} {g g' : Comp.Gen TM} (hr : e.req = [])
    (hE : softEmit o e g = some ((), g')) (N0 : Nat) : Census g g' N0 (fun _ => False) := by
  have hg : g' = g := by
    unfold softEmit at hE
    rw [if_pos hr] at hE
    have hE' : some ((), g) = some ((), g') := hE
    cases hE'
    rfl
  rw [hg]
  exact Census.refl g N0

/-- A real read of an op is a register of the op. -/
theorem poleReads_regs {gul : Noun} {p : Pole} {k : Nat} (h : k ∈ Path.poleReads gul p) : k ∈ poleRegs p := by
  cases p <;> simp only [Path.poleReads, poleRegs] at h ⊢ <;> (try split at h) <;> (try simp_all) <;>
    (rcases h with h | h <;> simp [h])

/-- A new op all of whose registers are below `N0` or at or above `lo` has the census of a new op, at the empty
set. -/
theorem cenNew_of_regs {N0 lo : Nat} {p : Pole} (h : ∀ x ∈ poleRegs p, x < N0 ∨ lo ≤ x) :
    (∀ r ∈ Path.poleReads (A 1) p, CenReg N0 lo (fun _ => False) r) ∧
      ∀ sr d, p = Pole.mov sr d → CenReg N0 lo (fun _ => False) sr := by
  refine ⟨fun r hr => ⟨h r (poleReads_regs hr), fun f => f⟩, fun sr d ep => ⟨h sr ?_, fun f => f⟩⟩
  rw [ep]
  simp [poleRegs]

/-- An argument of a jump of an end is a register of the end. -/
theorem jmpArg_regs {f : Termin} {j : Jmp} {r : Nat} (hj : j ∈ getJmps f) (hr : some r ∈ j.args) :
    r ∈ finRegs f := by
  have hjr : r ∈ Formalization.SkaModel.Opt.jmpRegs j := List.mem_filterMap.2 ⟨some r, hr, rfl⟩
  cases f <;> simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj <;>
    simp only [finRegs, List.mem_cons, List.mem_append]
  all_goals first
    | (rcases hj with rfl | rfl <;> simp [hjr])
    | (subst hj; exact hjr)

/-- A real read of an end is a register of the end. -/
theorem finReads_fr {f : Termin} {k : Nat} (hk : k ∈ Path.finReads f) : k ∈ finRegs f := by
  cases f <;> simp only [Path.finReads, finRegs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.mem_append] at hk ⊢
  all_goals first
    | exact Or.inl hk
    | exact hk
    | (rcases hk with h | h
       · exact Or.inl h
       · exact Or.inr (Or.inl h))

/-- **The census at the empty set, block by block**: every block stays a block with its parameters; an op behind
is an op in front or all its registers are below `N0` or made in the step; an end behind is the end of a block
in front, or all its registers are so and none of its jumps passes `~`. -/
theorem Census.of_blocks {g g' : Comp.Gen TM} {N0 : Nat} (hre : g.re ≤ g'.re) (hcd : g'.cond = g.cond)
    (hkeep : ∀ k b0, HoonMap.get g.blocks k = some b0 → ∃ b, HoonMap.get g'.blocks k = some b ∧ b.par = b0.par)
    (hblk : ∀ k b, HoonMap.get g'.blocks k = some b →
      (∀ p ∈ b.body, (∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ p ∈ b0.body) ∨
        ∀ r ∈ poleRegs p, r < N0 ∨ g.re ≤ r) ∧
      ((∃ k0 b0, HoonMap.get g.blocks k0 = some b0 ∧ b0.fin = b.fin) ∨
        ((∀ r ∈ finRegs b.fin, r < N0 ∨ g.re ≤ r) ∧ ∀ j ∈ getJmps b.fin, Option.none ∉ j.args))) :
    Census g g' N0 (fun _ => False) := by
  refine ⟨hre, hcd, fun _ h => h.elim, hkeep, ?_, ?_, ?_, ?_⟩
  · intro k b p hb hp
    rcases (hblk k b hb).1 p hp with c | c
    · exact Or.inl c
    · exact Or.inr (cenNew_of_regs c)
  · intro k b r hb hr
    rcases (hblk k b hb).2 with ⟨k0, b0, hb0, hf⟩ | ⟨c, _⟩
    · exact Or.inl ⟨k0, b0, hb0, by rw [hf]; exact hr⟩
    · exact Or.inr ⟨c r (finReads_fr hr), fun f => f⟩
  · intro k b j r hb hj hr
    rcases (hblk k b hb).2 with ⟨k0, b0, hb0, hf⟩ | ⟨c, _⟩
    · exact Or.inl ⟨k0, b0, j, hb0, by rw [hf]; exact hj, hr⟩
    · exact Or.inr ⟨c r (jmpArg_regs hj hr), fun f => f⟩
  · intro k b j hb hj hn
    rcases (hblk k b hb).2 with ⟨k0, b0, hb0, hf⟩ | ⟨_, c⟩
    · exact Or.inl ⟨k0, b0, hb0, by rw [hf]; exact hj⟩
    · exact absurd hn (c j hj)

#print axioms census_noreq
#print axioms Census.of_blocks
#print axioms cenNew_of_regs

end Formalization.SkaModel.Total
