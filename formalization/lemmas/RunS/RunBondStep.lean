import lemmas.RunS.RunEquiv

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# (BOND-POS): the steps that keep it, upstream of the laws (track RN1, Fable 5.2, thirty-fourth run, 2026-12-21)

`BondPos`, its frame `BFr` and `BondPos.step` are in `RunHop.lean`.  Here: the step from the raw blocks
(`BondPos.stepRaw`), the step that retires labels with ops in front of bonds (`BondPos.retireL`, the shape of
`+lerf`) and the step that leaves the blocks of the bonds (`BondPos.ofFrame`).  Each takes the pure facts about
nodes and needs as the hypothesis `BAlg` (`RunHop.lean`), which `bAlg` of `RunBondAlg.lean` proves: the files
with those proofs are downstream of the laws that cite the gates.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **`BondPos.step` from the raw blocks**: the same frame, with the block of the bond read in `blocks.gen`.
The proxies below the old `re-gen` are the same, and no register of the ops put in front is a proxy behind. -/
theorem BondPos.stepRaw {s s' : GenSf TM} (h : BondPos s) (al : BAlg) (hok : StOK s)
    (hcd : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hso : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.ned = c.ned ∧
      ∀ q ∈ c'.req, q ∈ c.req ∨ ∃ l p, HoonMap.get s.sofp l = some p ∧ p.o = o ∧ Sub p.node q.2.2.1)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node)
    (hbl : ∀ o c', HoonMap.get s'.soft o = some c' → ∀ b', HoonMap.get s'.g.blocks o = some b' →
      ∃ b K, HoonMap.get s.g.blocks o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, HoonMap.get s'.g.cond y = Option.none ∧
          (∀ q ∈ c'.req, q.2.2.1 ≠ 0 → ¬ BelowAt c'.ned 1 q.2.2.1 y) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c'.ned 1 p.node y) :
    BondPos s' := by
  refine h.step al hso hsp (fun o c' hc' bu' hbu' => ?_)
  rw [get_unpM] at hbu'
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hbu'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  refine ⟨renBlob (unproxy s.g.cond) b, K, by rw [get_unpM, hb]; rfl, ?_, fun op hop y hy => (hK op hop y hy).2⟩
  show b'.body.map (renPole (unproxy s'.g.cond)) = K ++ b.body.map (renPole (unproxy s.g.cond))
  rw [hbody, List.map_append]
  congr 1
  · refine (List.map_congr_left fun op hop => ?_).trans (List.map_id K)
    exact renPole_id _ op (fun y hy => unproxy_fix (hK op hop y hy).1)
  · refine List.map_congr_left fun op hop => renPole_congr _ _ op (fun y hy => ?_)
    have hy' : y < s.g.re := hok.uses o b hb y
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, hy⟩))
    unfold unproxy; rw [hcd y hy']

/-- **(BOND-POS) across a step that retires soft labels and puts ops in front of bonds** (the shape of the whole
of `+lerf`, `LerfPost`): the open calls are the same, every label behind is a label before, and each register
that an op put in front of the block of a bond names is none of the callee's, or a register of the part of the
callee's need at the node of a label of the call that the step retired.  The nodes that are left are apart from
the node of a retired label ((NODES), (LAB-REQ)). -/
theorem BondPos.retireL {s s' : GenSf TM} (hB : BondPos s) (al : BAlg) (hok : StOK s) (hR : ReqN s) (hso : s'.soft = s.soft)
    (hsp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p)
    (hbl : ∀ o c, HoonMap.get s.soft o = some c → ∀ b', HoonMap.get (unpM s'.g) o = some b' →
      ∃ b K, HoonMap.get (unpM s.g) o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, y ∉ flattenNeed c.ned ∨
          ∃ x sp, HoonMap.get s.sofp x = some sp ∧ sp.o = o ∧ HoonMap.get s'.sofp x = Option.none ∧
            RegAt c.ned 1 sp.node y) : BondPos s' := by
  refine hB.step al (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩)
    (fun l p hl => ⟨l, p, hsp l p hl, rfl, al.subRefl _⟩) ?_
  intro o c' hc' b' hb'
  rw [hso] at hc'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  refine ⟨b, K, hb, hbody, fun op hop y hy => ?_⟩
  have hnd := (hok.dom.shape o c' hc').nodup
  rcases hK op hop y hy with hno | ⟨x, sp, hx, hspo, hgone, hr⟩
  · exact ⟨fun q hq hq0 => al.nmem _ _ _ _ hno, fun l p hl hpo hp0 => al.nmem _ _ _ _ hno⟩
  · subst hspo
    refine ⟨fun q hq hq0 => al.apart _ _ _ _ hnd hr hq0 (hR.2 x sp hx c' hc' q hq), fun l p hl hpo hp0 => ?_⟩
    have hl' := hsp l p hl
    have hne : l ≠ x := fun e => by rw [e, hgone] at hl; cases hl
    exact al.apart _ _ _ _ hnd hr hp0 (hok.dom.nodes x l sp p hx hl' (fun e' => hne e'.symm) hpo.symm)

/-- (BOND-POS) across a step that leaves the block of every bond as it was (a new block, a step in front of
other blocks): the open calls are the same and every label behind is at or under an old label of its call. -/
theorem BondPos.ofFrame {s s' : GenSf TM} (hB : BondPos s) (al : BAlg) (hso : s'.soft = s.soft)
    (hfr : ∀ o c, HoonMap.get s.soft o = some c → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node) : BondPos s' := by
  refine hB.step al (fun o c' hc' => ⟨c', by rw [hso] at hc'; exact hc', rfl, fun q hq => Or.inl hq⟩) hsp ?_
  intro o c' hc' b' hb'
  rw [hso] at hc'
  rw [hfr o c' hc'] at hb'
  exact ⟨b', [], hb', rfl, fun op hop => by cases hop⟩

end Formalization.SkaModel.RunSpec
