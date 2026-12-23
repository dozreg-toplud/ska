import lemmas.RunS.RunVwKit4

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view clauses of the law: the combinators of the bundle (track V, run four, 2026-12-23)

The field `vw` of `Post` / `PostN0` (`RunLaw.lean`, `RunNext.lean`) is the bundle `VwF` / `VwN` of the three view
clauses (`RunVwDef.lean`).  This file has what a compositional site pays with:

* `viewE_eq`, `SrcNDv.eq`: the view and (SRC-ND) read the blocks, the proxies, the calls and the soft labels of a
  state, and nothing else (`re-gen` set back, `rew`).
* **`VwN.then`**: two calls in a row toward a goal with a need, the second from a state with the view of the
  state the first handed back.
* **`VwF.then`**: a call toward a flat goal, then a call toward what it handed back.
* `VwN.same` (a step that changes no block), `VwF.base` (the base state with `re-gen` set forward).
* **`VwN.emit`**, **`VwF.emit`** (from `vw_emit`): `+emit` of one block whose jumps pass no argument, all three
  clauses.
* `VwN.inc`: the worked example, the block of `[%4 p]` (paid at `four_next` of `RunOpsNext.lean`).
* `PostN0.entL`, `PostN0.softWas`, `PostN0.regsL`: the three facts of the first call that `VwN.then` takes, read
  off the law; `Post.entL`, `Post.regsL` for `VwF.then`.
* **`PostN0.vwThen`**, **`Post.vwThen`**: the two compositions as the sites use them.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-- The view reads the blocks, the proxies, the calls and the soft labels of a state, and nothing else. -/
theorem viewE_eq {ents : List (LazyEnt LS)} {s s' : GenSf TM} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) : viewE ents s' = viewE ents s :=
  viewE_congr hbl hso hsp (fun k b _ => ⟨fun x _ => by rw [hc], fun p _ x _ => by rw [hc], fun x _ => by rw [hc]⟩)

/-- (SRC-ND) beside a state reads its calls and its proxies. -/
theorem SrcNDv.eq {G : BG} {s s' : GenSf TM} (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (h : SrcNDv G s) : SrcNDv G s' := by
  intro o c hc' q hq
  rw [hso] at hc'
  rw [hc]
  exact h o c hc' q hq

/-- (SRC-NS) beside a state reads its calls and its proxies. -/
theorem SrcNS.eq {G : BG} {s s' : GenSf TM} {t : Nat} {g : List Nat} (hc : s'.g.cond = s.g.cond)
    (hso : s'.soft = s.soft) (h : SrcNS G s t g) : SrcNS G s' t g := by
  intro o c hc' q hq hg
  rw [hso] at hc'
  rw [hc]
  exact h o c hc' q hq hg

/-- (SRC-NS) for fewer registers. -/
theorem SrcNS.mono {G : BG} {s : GenSf TM} {t : Nat} {g g' : List Nat} (h : SrcNS G s t g)
    (hg : ∀ r ∈ g', r ∈ g) : SrcNS G s t g' := fun o c hc q hq hf hm => h o c hc q hq hf (hg _ hm)

/-- (ENT-FAR) beside a state reads its soft labels. -/
theorem EntFar.eq {G : BG} {s s' : GenSf TM} {E : List (LazyEnt LS)} {t : Nat} (hsp : s'.sofp = s.sofp)
    (h : EntFar G s E t) : EntFar G s' E t := by
  intro e he p hp
  rw [hsp] at hp
  exact h e he p hp

/-- (ENT-FAR) of fewer entries. -/
theorem EntFar.sub {G : BG} {s : GenSf TM} {E E' : List (LazyEnt LS)} {t : Nat} (h : EntFar G s E t)
    (hE : ∀ e ∈ E', e ∈ E) : EntFar G s E' t := fun e he => h e (hE e he)

/-- (ENT-FAR) of no entry. -/
theorem EntFar.nil (G : BG) (s : GenSf TM) (t : Nat) : EntFar G s [] t := fun e he => by cases he

/-- A block that reaches a label that no block jumps to is the block at that label. -/
theorem gFrom_noJmp {ents : List (LazyEnt LS)} {s : GenSf TM} {t : Nat}
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) {k z : Nat}
    (h : GFrom (viewE ents s) k z) (hz : z = t) : k = t := by
  induction h with
  | refl x => exact hz
  | step hb hj _ ih =>
    obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf ents s hb
    have hm := hjj _ hj
    rw [ih hz] at hm
    exact absurd hm (hnj _ b0 hb0)

/-- (ARG-NS) toward a label that no block jumps to, for any registers: no jump reaches it. -/
theorem ArgNS.of_noJmp {ents : List (LazyEnt LS)} {s : GenSf TM} {t : Nat}
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) (X : List Nat) :
    ArgNS (viewE ents s) t X := by
  intro y b j hb hj r hr hg
  obtain ⟨b0, hb0, hjj⟩ := viewE_viewOf ents s hb
  have hm := hjj _ hj
  rw [gFrom_noJmp hnj hg rfl] at hm
  exact absurd hm (hnj _ b0 hb0)

/-- (SRC-NS) toward a label that no block jumps to and that is no block of a bond, for any registers: no block
of a bond reaches it. -/
theorem SrcNS.of_noJmp {ents : List (LazyEnt LS)} {s : GenSf TM} {t : Nat}
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin)
    (hso : HoonMap.get s.soft t = none) (g : List Nat) : SrcNS (viewE ents s) s t g := by
  intro o c hc q hq hg
  rw [gFrom_noJmp hnj hg rfl, hso] at hc
  cases hc

/-- (ENT-FAR) toward such a label, for any entries: a soft label names an open call (`hsp`, the field `sofp`
of `StOK`), and the block of its bond does not reach the label. -/
theorem EntFar.of_noJmp {ents : List (LazyEnt LS)} {s : GenSf TM} {t : Nat}
    (hsp : ∀ l p, HoonMap.get s.sofp l = some p → (HoonMap.get s.soft p.o).isSome = true)
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin)
    (hso : HoonMap.get s.soft t = none) (E : List (LazyEnt LS)) : EntFar (viewE ents s) s E t := by
  intro e _ p hp hg
  have h1 := hsp _ p hp
  rw [gFrom_noJmp hnj hg rfl, hso] at h1
  cases h1

/-- **The SRC third of a side in a state with the same blocks, proxies, calls and soft labels.** -/
theorem SrcSide.eq {s s' : GenSf TM} {E F : List (LazyEnt LS)} {t : Nat} {g : List Nat}
    (hbl : s'.g.blocks = s.g.blocks) (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hsp : s'.sofp = s.sofp) (h : SrcSide s E F t g) : SrcSide s' E F t g := by
  have hV : viewE (E ++ F) s' = viewE (E ++ F) s := viewE_eq hbl hc hso hsp
  unfold SrcSide
  rw [hV]
  exact ⟨⟨SrcNDv.eq hc hso h.1.1, SrcAp.eq hc hso hsp h.1.2⟩, SrcNS.eq hc hso h.2.1, EntFar.eq hsp h.2.2⟩

/-- **Two calls in a row toward a goal with a need**: the first from `sa` to `s1` toward `[laz th]`, handing back
`nq`; the second from `s1'` (the state `s1`, or `s1` with `re-gen` set back) toward `nq`, handing back `nex`. -/
theorem VwN.then {sa s1 s1' sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nq nex : NextL LS}
    (h1 : VwN sa s1 laz th nq) (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : sa.g.bo ≤ s1'.g.bo) (hre : sa.g.re ≤ s1'.g.re)
    (hent : ∀ q ∈ nq.laz.ents, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o)
    (hwas : ∀ l, l < sa.g.bo → (HoonMap.get s1.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true)
    (hregs : ∀ r ∈ lazyRegs nq.laz, sa.g.re ≤ r ∨ r ∈ lazyRegs laz) : VwN sa sb laz th nex := by
  have hF1 : ∀ F, FlightOK sa F → FlightOK s1' F := fun F hF => hF.le hbo
  have hA1 : ∀ F, FlightOK sa F → FlightApart sa laz F → FlightApart s1' nq.laz F := fun F hF hA => by
    have h := FlightApart.keep (sb := s1) (nex := nq) hA hF hent hwas
    intro q hq hs
    rw [hsp] at hs
    exact h q hq hs
  have hV : ∀ ents, viewE ents s1' = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F hF hA => ?_, fun F X hF hA hFr hX hND hNS => ?_, fun F X hF hA hFr hX h0 => ?_⟩
  · have b := h2.live F (hF1 F hF) (hA1 F hF hA)
    rw [hV] at b
    exact (h1.live F hF hA).then b
  · obtain ⟨a1, a2⟩ := h1.arg F X hF hA hFr hX hND hNS
    refine h2.arg F X (hF1 F hF) (hA1 F hF hA) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, fun hm => ?_⟩) (by rw [hV]; exact a1) (by rw [hV]; exact a2)
    rcases hregs r hm with h | h
    · have := (hX r hr).1
      omega
    · exact (hX r hr).2 h
  · have a := h1.src F X hF hA hFr hX h0
    refine h2.src F X (hF1 F hF) (hA1 F hF hA) (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr).1 hre,
      fun hm => ?_⟩) (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr).1 hre, fun hm => ?_⟩)
      (SrcSide.eq hbl hc hso hsp a)
    · rcases hregs r hm with h | h
      · have := (hFr e he r hr).1
        omega
      · exact (hFr e he r hr).2 h
    · rcases hregs r hm with h | h
      · have := (hX r hr).1
        omega
      · exact (hX r hr).2 h

/-- **A call toward a flat goal with the heads `H`, then a call toward what it handed back.** -/
theorem VwF.then {sa s1 s1' sb : GenSf TM} {H : List Nat} {nq nex : NextL LS}
    (h1 : VwF sa s1 H nq) (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : sa.g.bo ≤ s1'.g.bo) (hre : sa.g.re ≤ s1'.g.re)
    (hent : ∀ q ∈ nq.laz.ents, sa.g.bo ≤ q.o) (hregs : ∀ r ∈ lazyRegs nq.laz, sa.g.re ≤ r) :
    VwF sa sb H nex := by
  have hF1 : ∀ F, FlightOK sa F → FlightOK s1' F := fun F hF => hF.le hbo
  have hA1 : ∀ F, FlightOK sa F → FlightApart s1' nq.laz F := fun F hF q hq _ e he heq => by
    have := hF e he
    have := hent q hq
    omega
  have hV : ∀ ents, viewE ents s1' = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F hF => ?_, fun F X hF hFr hX hND hNS => ?_, fun F X hF hFr hX h0 hS => ?_⟩
  · have b := h2.live F (hF1 F hF) (hA1 F hF)
    rw [hV] at b
    exact (h1.live F hF).then b
  · obtain ⟨a1, a2⟩ := h1.arg F X hF hFr hX hND hNS
    exact h2.arg F X (hF1 F hF) (hA1 F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr) hre, fun hm => by
        have := hregs r hm
        have := hX r hr
        omega⟩) (by rw [hV]; exact a1) (by rw [hV]; exact a2)
  · have a := h1.src F X hF hFr hX h0 hS
    exact h2.src F X (hF1 F hF) (hA1 F hF) (fun e he r hr => ⟨Nat.lt_of_lt_of_le (hFr e he r hr) hre, fun hm => by
        have := hregs r hm
        have := hFr e he r hr
        omega⟩) (fun r hr => ⟨Nat.lt_of_lt_of_le (hX r hr) hre, fun hm => by
        have := hregs r hm
        have := hX r hr
        omega⟩) (SrcSide.eq hbl hc hso hsp a)

/-- **A step that leaves the blocks, the proxies, the calls and the soft labels as they are hands the goal back**
(`PostN.same`): the view is the same. -/
theorem VwN.same {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (hbl : s'.g.blocks = s.g.blocks)
    (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) : VwN s s' laz th ⟨laz, th⟩ := by
  have hV : ∀ ents, viewE ents s' = viewE ents s := fun ents => viewE_eq hbl hc hso hsp
  refine ⟨fun F _ _ => LiveRel.sameView (hV _) (fun _ h => h) (fun _ h => h),
    fun F X _ _ _ _ hND hNS => ?_, fun F X _ _ _ _ h0 => SrcSide.eq hbl hc hso hsp h0⟩
  show ArgND (viewE (laz.ents ++ F) s') ∧ ArgNS (viewE (laz.ents ++ F) s') th.there _
  rw [hV]
  exact ⟨hND, hNS⟩

/-- **The flat clauses from a base state with the same view** (`re-gen` set forward before the call). -/
theorem VwF.base {sa sa' sb : GenSf TM} {H : List Nat} {nex : NextL LS} (h : VwF sa' sb H nex)
    (hbl : sa'.g.blocks = sa.g.blocks) (hc : sa'.g.cond = sa.g.cond) (hso : sa'.soft = sa.soft)
    (hsp : sa'.sofp = sa.sofp) (hbo : sa'.g.bo = sa.g.bo) (hre : sa.g.re ≤ sa'.g.re) : VwF sa sb H nex := by
  have hV : ∀ ents, viewE ents sa' = viewE ents sa := fun ents => viewE_eq hbl hc hso hsp
  have hF' : ∀ F, FlightOK sa F → FlightOK sa' F := fun F hF e he => by rw [hbo]; exact hF e he
  refine ⟨fun F hF => ?_, fun F X hF hFr hX hND hNS => ?_, fun F X hF hFr hX h0 hS => ?_⟩
  · have a := h.live F (hF' F hF)
    rw [hV] at a
    exact a
  · exact h.arg F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre) (by rw [hV]; exact hND)
      (fun x hx => by rw [hV]; exact hNS x hx)
  · exact h.src F X (hF' F hF) (fun e he r hr => Nat.lt_of_lt_of_le (hFr e he r hr) hre)
      (fun r hr => Nat.lt_of_lt_of_le (hX r hr) hre)
      ⟨by rw [hV]; exact SrcNDv.eq hc hso h0.1, SrcAp.eq hc hso hsp h0.2⟩
      (fun x hx => by rw [hV]; exact SrcNS.eq hc hso (hS x hx))

/-! ## One new block whose jumps pass no argument (`+emit`) -/

/-- **The three clauses of `+emit` of one block `b` whose jumps pass no argument**, for a list `F` of entries in
flight: from the state `s1`, whose view is the view of `s0` (`s0` is `s1`, or `s1` with `re-gen` grown), to
`emitS s0 b`.  (LIVE-REL) toward the heads `H` with the registers `gs`, handing back the new label with `sr`
(`LiveRel.emitOf`); (ARG-ND) is kept and (ARG-NS) holds toward the new label for any registers (`ArgND.emit`,
`ArgNS.emit_new`); (SRC-ND) is kept (`SrcNDv.step`: a new block is below no block of a bond). -/
theorem vw_emit {s1 s0 : GenSf TM} {b : Blob} {H gs sr : List Nat} {F : List (LazyEnt LS)}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hF : FlightOK s1 F)
    (hself : ∀ t ∈ finTargets b.fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ sr)
    (htgt : ∀ t ∈ finTargets b.fin, t ∈ H)
    (hdef : ∀ r ∈ gs, r ∉ blockDefs (renBlob (unproxy s0.g.cond) b) → r ∈ sr) :
    LiveRel (viewE F s1) (viewE F (emitS s0 b)) H gs [s0.g.bo] sr ∧
      (ArgND (viewE F s1) → ArgND (viewE F (emitS s0 b))) ∧
      (∀ X : List Nat, ArgNS (viewE F (emitS s0 b)) s0.g.bo X) ∧
      (SrcNDv (viewE F s1) s1 ∧ SrcAp F s1 →
        SrcNDv (viewE F (emitS s0 b)) (emitS s0 b) ∧ SrcAp F (emitS s0 b)) ∧
      (∀ (g : List Nat) (E' : List (LazyEnt LS)), SrcNS (viewE F (emitS s0 b)) (emitS s0 b) s0.g.bo g ∧
        EntFar (viewE F (emitS s0 b)) (emitS s0 b) E' s0.g.bo) := by
  have hlab := hok0.lab
  have hhead : ∀ o c, HoonMap.get s0.soft o = some c → c.head ≠ s0.g.bo := fun o c hc' => by
    obtain ⟨bh, hbh, _, _⟩ := (hok0.dom.shape o c hc').head
    exact Nat.ne_of_lt (hlab _ _ hbh).1
  have hV : ∀ ents, viewE ents s0 = viewE ents s1 := fun ents => viewE_eq hbl hc hso hsp
  have hF0 : FlightOK s0 F := fun e he => by rw [hbo]; exact hF e he
  have hG' : ∀ k, viewE F (emitS s0 b) k =
      if k = s0.g.bo then some (renBlob (unproxy s0.g.cond) b) else viewE F s1 k := by
    intro k
    by_cases hk : k = s0.g.bo
    · rw [if_pos hk, hk]
      exact viewE_emitS_new F s0 b h0 (entOwn_nil (fun e he => Nat.ne_of_lt (hF0 e he))) (entSoft_nil hhead)
        (reqOps_nil hhead)
    · rw [if_neg hk, viewE_emitS_old F s0 b hk, hV]
  have hno : ∀ y b0 j, viewE F s1 y = some b0 → j ∈ getJmps b0.fin → j.there ≠ s0.g.bo := by
    intro y b0 j hy hj
    rw [← hV] at hy
    obtain ⟨br, hbr, hjj⟩ := viewE_viewOf F s0 hy
    exact Nat.ne_of_lt ((hlab _ _ hbr).2 _ (hjj j hj))
  have hselfJ : ∀ j ∈ getJmps (renBlob (unproxy s0.g.cond) b).fin, j.there ≠ s0.g.bo :=
    fun j hj => Nat.ne_of_lt (hself _ (renFin_tgt hj))
  have hargsJ : ∀ j ∈ getJmps (renBlob (unproxy s0.g.cond) b).fin, ∀ r, some r ∈ j.args → False := by
    intro j hj r hr
    have hj' : j ∈ getJmps (renFin (unproxy s0.g.cond) b.fin) := hj
    rw [getJmps_ren] at hj'
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.1 hj'
    have e := hargs j0 hj0
    simp [renJmp, e] at hr
  refine ⟨?_, fun hND => ArgND.emit hND hG' hno hselfJ (fun j hj r hr _ => hargsJ j hj r hr),
    fun X => ArgNS.emit_new hG' hno hselfJ X, fun hS => ⟨?_, SrcAp.eq (s := s1) (s' := emitS s0 b) hc hso hsp hS.2⟩,
    fun g E' => ⟨fun o c' hc' q hq hg => ?_, fun e he p hp hg => ?_⟩⟩
  · have h := LiveRel.emitOf (ents := F) (s := s0) (b := b) (H := H) (gs := gs) (s' := sr) hlab h0 hF0 hhead hself
      hread htgt hdef
    rw [hV] at h
    exact h
  · refine SrcNDv.step (s := s1) (s' := emitS s0 b) hS.1 (fun _ => False) (fun o x ho hd => ?_)
      (fun o c' q hc' hq => ?_)
    · obtain ⟨z, bz, hg, hz, hx⟩ := hd
      have ho0 : (HoonMap.get s0.soft o).isSome = true := ho
      obtain ⟨c, hcc⟩ := Option.isSome_iff_exists.1 ho0
      obtain ⟨g1, g2⟩ := gFrom_emit hG' hno hg (Nat.ne_of_lt (hok0.key_lt hcc))
      rw [hG' z, if_neg g2] at hz
      exact Or.inl ⟨z, bz, g1, hz, hx⟩
    · have hc0 : HoonMap.get s0.soft o = some c' := hc'
      rw [hso] at hc0
      exact Or.inl ⟨c', hc0, hq, (by show unproxy s0.g.cond q.1 = unproxy s1.g.cond q.1; rw [hc]), fun h => h⟩
  · have hc0 : HoonMap.get s0.soft o = some c' := hc'
    exact absurd rfl (gFrom_emit hG' hno hg (Nat.ne_of_lt (hok0.key_lt hc0))).2
  · have hp0 : HoonMap.get s0.sofp e.o = some p := hp
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hok0.sofp e.o p hp0)
    exact absurd rfl (gFrom_emit hG' hno hg (Nat.ne_of_lt (hok0.key_lt hc0))).2

/-- **`+emit` of one block toward a goal with a sure need and no entry, handing back a sure need at the new
block** (`CallExt.postN`: the block of an op, `[%4 p]`, `[%3 p]`, ..): every register that the block reads before
it defines it is of the need handed back; its targets are the goal's target; a register of the goal's need that
the block does not define is of the need handed back. -/
theorem VwN.emit {s1 s0 : GenSf TM} {b : Blob} {surG surN : Sure LS} {thG : Jmp}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hself : ∀ t ∈ finTargets b.fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ flattenNeed surN.ned)
    (htgt : ∀ t ∈ finTargets b.fin, t = thG.there)
    (hdef : ∀ r ∈ flattenNeed surG.ned, r ∉ blockDefs (renBlob (unproxy s0.g.cond) b) → r ∈ flattenNeed surN.ned) :
    VwN s1 (emitS s0 b) (ofSure surG) thG ⟨ofSure surN, jmp0 s0.g.bo⟩ := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := [thG.there]) (gs := flattenNeed surG.ned) (sr := flattenNeed surN.ned) hbl hc hso hsp
      hbo hok0 h0 hF hself hargs hread (fun t ht => List.mem_singleton.2 (htgt t ht)) hdef
  exact ⟨fun F hF _ => (K F hF).1, fun F X hF _ _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ _ hS => ⟨(K F hF).2.2.2.1 hS.1, (K F hF).2.2.2.2 _ _⟩⟩

/-- **`+emit` of one block toward a flat goal with the heads `H`, handing back a sure need at the new block**
(`CallExt.post`). -/
theorem VwF.emit {s1 s0 : GenSf TM} {b : Blob} {surN : Sure LS} {H : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hself : ∀ t ∈ finTargets b.fin, t < s0.g.bo) (hargs : ∀ j ∈ getJmps b.fin, j.args = [])
    (hread : ∀ i r, ReadAt (renBlob (unproxy s0.g.cond) b) i r → r ∉ (renBlob (unproxy s0.g.cond) b).par →
      r ∉ ((renBlob (unproxy s0.g.cond) b).body.take i).filterMap aliasDst → r ∈ flattenNeed surN.ned)
    (htgt : ∀ t ∈ finTargets b.fin, t ∈ H) :
    VwF s1 (emitS s0 b) H ⟨ofSure surN, jmp0 s0.g.bo⟩ := by
  have K := fun (F : List (LazyEnt LS)) (hF : FlightOK s1 F) =>
    vw_emit (b := b) (H := H) (gs := []) (sr := flattenNeed surN.ned) hbl hc hso hsp
      hbo hok0 h0 hF hself hargs hread htgt (fun r hr => by cases hr)
  exact ⟨fun F hF => (K F hF).1, fun F X hF _ _ hND _ => ⟨(K F hF).2.1 hND, (K F hF).2.2.1 _⟩,
    fun F X hF _ _ hS _ => ⟨(K F hF).2.2.2.1 hS, (K F hF).2.2.2.2 _ _⟩⟩

/-- **The block `[~ [%inc arg pro]~ %hop t]` of `[%4 p]`** (Hoon lines 4149 to 4159) toward a goal with the one
register `pro` at the block `t`: it reads the new register `arg` alone, which is the need it hands back, and
defines `pro`, the one register the goal's block asks for. -/
theorem VwN.inc {s1 s0 : GenSf TM} {a pro t : Nat} (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond)
    (hso : s0.soft = s1.soft) (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0)
    (ht : t < s0.g.bo) (hac : HoonMap.get s0.g.cond a = none) (hpc : HoonMap.get s0.g.cond pro = none)
    (hne : a ≠ pro) :
    VwN s1 (emitS s0 ⟨[], [Pole.inc a pro], Termin.hop (jmp0 t)⟩)
      (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 t) ⟨ofSure (lazyReg a), jmp0 s0.g.bo⟩ := by
  have hup : unproxy s0.g.cond pro = pro := by simp [unproxy, hpc]
  have hur : unproxy s0.g.cond a = a := by simp [unproxy, hac]
  have hbl' : renBlob (unproxy s0.g.cond) ⟨[], [Pole.inc a pro], Termin.hop (jmp0 t)⟩ =
      ⟨[], [Pole.inc a pro], Termin.hop (jmp0 t)⟩ := by
    simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map_cons, List.map_nil, hup, hur]
  refine VwN.emit hbl hc hso hsp hbo hok0 (by omega) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp [finTargets, jmp0] at hx
    rw [hx]; exact ht
  · intro j hj
    simp [getJmps, jmp0] at hj
    rw [hj]
  · rw [hbl']
    intro i r hr _ _
    rcases readAt_iff.1 hr with ⟨op, hop, h⟩ | ⟨-, h⟩
    · rcases i with _ | i
      · simp at hop
        subst hop
        simp [aliasReads, aliasDst, Opt.poleRegs, List.erase_cons, hne] at h
        simp [lazyReg, flattenNeed, h]
      · simp at hop
    · simp [finRegs, Opt.jmpRegs, jmp0] at h
  · intro x hx
    simp [finTargets, jmp0] at hx
    exact hx
  · rw [hbl']
    intro r hr hnd
    simp [flattenNeed] at hr
    simp [blockDefs, aliasDst, hr] at hnd

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Total (VwN VwF VwTodo)

/-- The entries of the need handed back, as a list of entries: at new labels or at labels of the goal's. -/
theorem PostN0.entL {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN0 sa sb laz th region nex W) : ∀ q ∈ nex.laz.ents, sa.g.bo ≤ q.o ∨ ∃ e ∈ laz.ents, e.o = q.o := by
  intro q hq
  rcases (P.ent ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1 with h | ⟨e, he, heo⟩
  · exact Or.inl h
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact Or.inr ⟨e0, he0, heo⟩

/-- An old label that is soft behind a call was soft before it. -/
theorem PostN0.softWas {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN0 sa sb laz th region nex W) (hG : GoalN sa laz th) :
    ∀ l, l < sa.g.bo → (HoonMap.get sb.sofp l).isSome = true → (HoonMap.get sa.sofp l).isSome = true := by
  intro l hl h
  by_cases he : ∃ q ∈ entries (A 0) laz whole, q.o = l
  · obtain ⟨q, hq, rfl⟩ := he
    rcases hG.ent q hq with ⟨hb, _⟩ | hs
    · cases hbb : HoonMap.get (unpM sa.g) q.o with
      | none => rw [hbb] at hb; cases hb
      | some b =>
        obtain ⟨b', hb', _⟩ := P.keep q.o b hbb
        rw [P.ok.not_label (by rw [hb']; rfl)] at h
        cases h
    · exact hs
  · rw [P.sofp_old l hl (fun q hq e => he ⟨q, hq, e⟩)] at h
    exact h

/-- **Two calls in a row toward a goal with a need, as a site pays them**: `Pq` from `sa` to `s1`, then a call
from `s1'` (`s1`, or `s1` with `re-gen` set back) toward what `Pq` handed back. -/
theorem PostN0.vwThen {sa s1 s1' sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq nex : NextL LS}
    (Pq : PostN0 sa s1 laz th region nq) (hG : GoalN sa laz th) (h1 : VwN sa s1 laz th nq)
    (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : s1'.g.bo = s1.g.bo) (hre : sa.g.re ≤ s1'.g.re) : VwN sa sb laz th nex :=
  h1.then h2 hbl hc hso hsp (by rw [hbo]; exact Pq.bo_le) hre Pq.entL (Pq.softWas hG)
    (fun r hr => (Pq.regs r hr).1)

/-- **A call toward a flat goal, then a call toward what it handed back, as a site pays them.** -/
theorem Post.vwThen {sa s1 s1' sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nq nex : NextL LS}
    {H : List Nat} (Pq : Post sa s1 goal region nq) (h1 : VwF sa s1 H nq) (h2 : VwN s1' sb nq.laz nq.th nex)
    (hbl : s1'.g.blocks = s1.g.blocks) (hc : s1'.g.cond = s1.g.cond) (hso : s1'.soft = s1.soft)
    (hsp : s1'.sofp = s1.sofp) (hbo : s1'.g.bo = s1.g.bo) (hre : sa.g.re ≤ s1'.g.re) : VwF sa sb H nex :=
  h1.then h2 hbl hc hso hsp (by rw [hbo]; exact Pq.bo_le) hre
    (fun q hq => (Pq.ent ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).1)
    (fun r hr => (Pq.regs r hr).1)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.VwN.then
#print axioms Formalization.SkaModel.Total.VwF.then
#print axioms Formalization.SkaModel.Total.VwN.same
#print axioms Formalization.SkaModel.Total.VwF.base
#print axioms Formalization.SkaModel.Total.VwN.emit
#print axioms Formalization.SkaModel.Total.VwF.emit
#print axioms Formalization.SkaModel.Total.VwN.inc
#print axioms Formalization.SkaModel.RunSpec.PostN0.vwThen
#print axioms Formalization.SkaModel.RunSpec.Post.vwThen
