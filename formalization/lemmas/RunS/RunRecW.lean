import lemmas.RunS.RunBondStep

/-! # (REC-W): the registers of the records of an open call are written once

Track RN1, thirty-ninth run (2026-12-22, Fable 5.2), step c of the brief: the two write facts `hnd` and `hRD`
that `preR_of` (`RunSoftCover.lean`) and `run_preR_of` (`RunSoftRest.lean`) take as hypotheses.

* `recRegs c`: the registers of the needs of the recorded requests of the call `c`, oldest record first.
* `RecW s` ((REC-W)): for every open call, these registers are distinct, and none is the destination of an op
  of the block of the bond of the call in the OPEN code (`unpM`, the proxies read through, as (BOND-POS) and
  the families read it).  `recW_iff`: it is exactly `hnd` with `hRD`.
* `RecW.ofNone`, `RecW.frame` (a step that keeps the open calls and the open code of the blocks of their
  bonds: `BFr`), `RecW.step` (a step that puts records in front of `req` and ops in front of the block of a
  bond: what it owes).

WHAT IS NOT HERE: no law carries (REC-W) yet.  It does not follow from (FAM-HOME): the block of the bond is a
home block of its call, and `Home` says nothing of two records of one call.  The sites that owe `RecW.step` are
the sites of `BK` (`WkS.bondPos`, `WkM.bondPos`, `LerfPost.bondPos`, `SFInv.bk`, `SplW.bk`, `IntW.bk`,
`bornS_bondPos`); everywhere else it is `RecW.frame`.  The statement was not executed as a row of its own: it
is the conjunction of the rows of `hnd` and `hRD` at the state that `+run` hands back.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

/-- The registers of the needs of the recorded requests of a call, oldest record first. -/
def recRegs (c : SoftCall) : List Nat := c.req.reverse.flatMap fun q => flattenNeed q.2.1

/-- **(REC-W)**: the registers of the records of an open call are distinct, and no op of the block of its bond
writes one (in the open code). -/
def RecW (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → (recRegs c).Nodup ∧
    ∀ b, HoonMap.get (unpM s.g) o = some b → ∀ r ∈ recRegs c, r ∉ b.body.filterMap Opt.aliasDst

theorem RecW.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : RecW s :=
  fun o c hc => by rw [h o] at hc; cases hc

/-- **(REC-W) is the two write facts of the records** (`hnd`, `hRD` of `preR_of`). -/
theorem recW_iff {s : GenSf TM} : RecW s ↔
    (∀ o e, HoonMap.get s.soft o = some e → (e.req.reverse.flatMap fun q => flattenNeed q.2.1).Nodup) ∧
    (∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, ∀ bO,
      HoonMap.get s.g.blocks o = some bO →
        r ∉ (bO.body.map (renPole (unproxy s.g.cond))).filterMap Opt.aliasDst) := by
  constructor
  · intro h
    refine ⟨fun o e he => (h o e he).1, fun o e he q hq r hr bO hb => ?_⟩
    exact (h o e he).2 (renBlob (unproxy s.g.cond) bO) (by rw [get_unpM, hb]; rfl) r
      (List.mem_flatMap.2 ⟨q, List.mem_reverse.2 hq, hr⟩)
  · rintro ⟨h1, h2⟩ o c hc
    refine ⟨h1 o c hc, fun b hb r hr => ?_⟩
    rw [get_unpM] at hb
    obtain ⟨bO, hbO, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨q, hq, hr'⟩ := List.mem_flatMap.1 hr
    exact h2 o c hc q (List.mem_reverse.1 hq) r hr' bO hbO

/-- **(REC-W) behind a step that keeps the open calls and the open code of the blocks of their bonds.** -/
theorem RecW.frame {s s' : GenSf TM} (h : RecW s) (hso : s'.soft = s.soft) (hbf : BFr s s') : RecW s' := by
  intro o c hc
  rw [hso] at hc
  obtain ⟨h1, h2⟩ := h o c hc
  refine ⟨h1, fun b hb => ?_⟩
  rw [hbf o c hc] at hb
  exact h2 b hb

/-- **What a step owes to (REC-W)**: every open call behind it is the open call at the same block before it
with records `Rn` in front of its `req`; the registers of the needs of `Rn` are distinct and none of them is a
register of an old record; the body of the block of the bond is the old body with ops `K` in front; no op of the
block behind writes a register of `Rn`, and no op of `K` writes a register of an old record. -/
theorem RecW.step {s s' : GenSf TM} (h : RecW s)
    (hst : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c Rn, HoonMap.get s.soft o = some c ∧
      c'.req = Rn ++ c.req ∧ (Rn.reverse.flatMap fun q => flattenNeed q.2.1).Nodup ∧
      (∀ q ∈ Rn, ∀ r ∈ flattenNeed q.2.1, r ∉ recRegs c) ∧
      ∀ b', HoonMap.get (unpM s'.g) o = some b' → ∃ b K, HoonMap.get (unpM s.g) o = some b ∧
        b'.body = K ++ b.body ∧
        (∀ q ∈ Rn, ∀ r ∈ flattenNeed q.2.1, r ∉ b'.body.filterMap Opt.aliasDst) ∧
        ∀ d ∈ K.filterMap Opt.aliasDst, d ∉ recRegs c) : RecW s' := by
  intro o c' hc'
  obtain ⟨c, Rn, hc, hreq, hnd, hap, hbl⟩ := hst o c' hc'
  obtain ⟨h1, h2⟩ := h o c hc
  have hrr : recRegs c' = recRegs c ++ Rn.reverse.flatMap fun q => flattenNeed q.2.1 := by
    unfold recRegs
    rw [hreq, List.reverse_append, List.flatMap_append]
  have hnew : ∀ r, (r ∈ Rn.reverse.flatMap fun q => flattenNeed q.2.1) → ∃ q ∈ Rn, r ∈ flattenNeed q.2.1 :=
    fun r hr => by
      obtain ⟨q, hq, hr'⟩ := List.mem_flatMap.1 hr
      exact ⟨q, List.mem_reverse.1 hq, hr'⟩
  rw [hrr]
  refine ⟨List.nodup_append.2 ⟨h1, hnd, fun a ha b hb hab => ?_⟩, fun b' hb' r hr => ?_⟩
  · obtain ⟨q, hq, hr'⟩ := hnew b hb
    rw [← hab] at hr'
    exact hap q hq a hr' ha
  · obtain ⟨b, K, hb, hbody, hn, hK⟩ := hbl b' hb'
    rcases List.mem_append.1 hr with hr | hr
    · rw [hbody, List.filterMap_append]
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hK r hm hr
      · exact h2 b hb r hr hm
    · obtain ⟨q, hq, hr'⟩ := hnew r hr
      exact hn q hq r hr'

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms recW_iff
open Formalization.SkaModel.RunSpec in
#print axioms RecW.frame
open Formalization.SkaModel.RunSpec in
#print axioms RecW.step
