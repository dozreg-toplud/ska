import lemmas.RunS.RunFamLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The generic leaves of (QUIET) and (NAMES) (track RN1, thirty-eighth run, Fable 5.2)

`Quiet s ep x` (the register occurs nowhere in the state but in the last op of the block `ep`) and
`Names sa sb R E` (the frame of the NAMES of a call) are in `RunFamDef.lean`.  This file has the leaves that
need no more than the family leaves of `RunFamLeaf.lean`, so that the first cases (`RunOne.lean`) can import it;
`Quiet.use` (across a `Step` with (USES)) is in `RunFamNames.lean`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The generic leaves of (QUIET) (the thirty-eighth run, second part)

A register that is quiet at `ep` stays quiet across a step that names it nowhere new.  The leaves follow those of
(FAM-HOME) (`FamHome.frame`, `.prep`, `.use`, `.emit`), with the register in place of a family. -/

/-- **(QUIET) across a step that opens no call and records nothing**: a block other than `ep` that names the
register behind the step is one that named it before (or holds the code of one, as the new block of a cut does);
the same of the ops in front of the last op of `ep` and of its terminator; a new proxy is not the register and
does not stand for it. -/
theorem Quiet.frame {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hreg : ∀ y b', HoonMap.get (unpM sb.g) y = some b' → y ≠ ep → x ∈ (b'.body.flatMap Opt.poleRegs ++ Opt.finRegs b'.fin) →
      ∃ y' b, y' ≠ ep ∧ HoonMap.get (unpM sa.g) y' = some b ∧ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)
    (hfin : ∀ b', HoonMap.get (unpM sb.g) ep = some b' →
      x ∈ b'.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b'.fin →
      (∃ b, HoonMap.get (unpM sa.g) ep = some b ∧ x ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin) ∨
        ∃ y' b, y' ≠ ep ∧ HoonMap.get (unpM sa.g) y' = some b ∧ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin)
    (hcond : ∀ k e, HoonMap.get sb.g.cond k = some e → HoonMap.get sa.g.cond k = some e ∨ (k ≠ x ∧ e.1 ≠ x))
    (hun : ∀ r, r < sa.g.re → unproxy sb.g.cond r = unproxy sa.g.cond r) : Quiet sb ep x := by
  refine ⟨fun y b' hb' hy hx => ?_, fun b' hb' hx => ?_, ?_, fun k e hk => ?_, fun y e' he' => ?_⟩
  · obtain ⟨y', b, hy', hb, hxb⟩ := hreg y b' hb' hy hx
    exact h.blk y' b hb hy' hxb
  · rcases hfin b' hb' hx with ⟨b, hb, hxb⟩ | ⟨y', b, hy', hb, hxb⟩
    · exact h.epi b hb hxb
    · exact h.blk y' b hb hy' hxb
  · cases hk : HoonMap.get sb.g.cond x with
    | none => rfl
    | some e =>
      rcases hcond x e hk with h1 | ⟨h1, _⟩
      · rw [h.nprox] at h1; cases h1
      · exact absurd rfl h1
  · rcases hcond k e hk with h1 | ⟨_, h2⟩
    · exact h.ndef k e h1
    · exact h2
  · rw [hso] at he'
    obtain ⟨a, b, c⟩ := h.call y e' he'
    refine ⟨a, b, fun q hq => ⟨?_, (c q hq).2⟩⟩
    rw [hun q.1 (hok.soft.req y e' he' q hq).1]
    exact (c q hq).1

/-- A state with the same open code, calls and proxies. -/
theorem Quiet.sameU {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hso : sb.soft = sa.soft)
    (hU : ∀ y, HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y) (hcond : sb.g.cond = sa.g.cond) :
    Quiet sb ep x :=
  ⟨fun y b hb => h.blk y b (by rw [← hU]; exact hb), fun b hb => h.epi b (by rw [← hU]; exact hb),
    by rw [hcond]; exact h.nprox, fun k e hk => h.ndef k e (by rw [← hcond]; exact hk),
    fun y e' he' => by rw [hcond]; exact h.call y e' (by rw [← hso]; exact he')⟩

/-- The same state with `re-gen` set to another value. -/
theorem Quiet.reSet {s : GenSf TM} {N ep x : Nat} :
    Quiet s ep x ↔ Quiet (⟨{ s.g with re := N }, s.soft, s.sofp⟩ : GenSf TM) ep x :=
  ⟨fun h => ⟨fun y b hb => h.blk y b hb, fun b hb => h.epi b hb, h.nprox, fun k e hk => h.ndef k e hk,
      fun y e' he' => h.call y e' he'⟩,
    fun h => ⟨fun y b hb => h.blk y b hb, fun b hb => h.epi b hb, h.nprox, fun k e hk => h.ndef k e hk,
      fun y e' he' => h.call y e' he'⟩⟩

/-- **(QUIET) across ops put in front of blocks** (`K`, as the open code reads them) that do not name the
register, the proxies and the calls the same.  The block `ep` may be one of them: its last op stays the last. -/
theorem Quiet.prep {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond) {K : Nat → List Pole}
    (hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, K y ++ b.body, b.fin⟩)
    (hK : ∀ y, ∀ p ∈ K y, x ∉ Opt.poleRegs p) : Quiet sb ep x := by
  have old : ∀ y b', HoonMap.get (unpM sb.g) y = some b' →
      ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ b' = ⟨b.par, K y ++ b.body, b.fin⟩ := by
    intro y b' hb'
    rw [hunp] at hb'
    cases hb : HoonMap.get (unpM sa.g) y with
    | none => rw [hb] at hb'; cases hb'
    | some b => rw [hb] at hb'; exact ⟨b, rfl, (Option.some.inj hb').symm⟩
  refine h.frame hok hso (fun y b' hb' hy hx => ?_) (fun b' hb' hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
  · obtain ⟨b, hb, rfl⟩ := old y b' hb'
    refine ⟨y, b, hy, hb, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.flatMap_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact absurd hxp (hK y p hp)
      · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  · obtain ⟨b, hb, rfl⟩ := old ep b' hb'
    refine Or.inl ⟨b, hb, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
      rcases mem_dropLast_append hp with hp | hp
      · exact absurd hxp (hK ep p hp)
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hxp⟩)
    · exact List.mem_append_right _ hx

/-- **(QUIET) across new blocks that do not name the register**, the old blocks, the calls and the proxies the
same. -/
theorem Quiet.newBlocks {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hep : ep < sa.g.bo)
    (hso : sb.soft = sa.soft) (hcond : sb.g.cond = sa.g.cond)
    (hold : ∀ y, y < sa.g.bo → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y)
    (hnew : ∀ y b, sa.g.bo ≤ y → HoonMap.get (unpM sb.g) y = some b → x ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin) : Quiet sb ep x := by
  refine h.frame hok hso (fun y b' hb' hy hx => ?_) (fun b' hb' hx => ?_)
    (fun k e hk => Or.inl (by rw [← hcond]; exact hk)) (fun r _ => by rw [hcond])
  · by_cases hlt : y < sa.g.bo
    · exact ⟨y, b', hy, by rw [← hold y hlt]; exact hb', hx⟩
    · exact absurd hx (hnew y b' (Nat.le_of_not_lt hlt) hb')
  · exact Or.inl ⟨b', by rw [← hold ep hep]; exact hb', hx⟩

/-- **(QUIET) across `+emit`** of a block that does not name the register as the open code reads the block. -/
theorem Quiet.emit {s : GenSf TM} {ep x : Nat} (h : Quiet s ep x) (hok : StOK s) (hep : ep < s.g.bo) (b : Blob)
    (hb : x ∉ (renBlob (unproxy s.g.cond) b).body.flatMap Opt.poleRegs ++
      Opt.finRegs (renBlob (unproxy s.g.cond) b).fin) : Quiet (emitS s b) ep x := by
  refine h.newBlocks hok hep rfl rfl (fun y hy => ?_) (fun y b' hy hb' => ?_)
  · rw [get_unpM_emitS, if_neg (by omega)]
  · rw [get_unpM_emitS] at hb'
    by_cases e : y = s.g.bo
    · rw [if_pos e] at hb'; cases hb'; exact hb
    · rw [if_neg e] at hb'
      rw [hok.unpM_none hy] at hb'; cases hb'

/-- **(QUIET) across a change of the calls alone**: the open code and the proxies the same, and no call of the
state behind names the register in its need, as its product, or in a recorded request. -/
theorem Quiet.ofCalls {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hg : sb.g = sa.g)
    (hc : ∀ y e', HoonMap.get sb.soft y = some e' →
      (∃ e0, HoonMap.get sa.soft y = some e0 ∧ e'.ned = e0.ned ∧ (e'.kin = 0 → e0.kin = 0 ∧ e'.pro = e0.pro) ∧
        ∀ q ∈ e'.req, q ∈ e0.req ∨ (unproxy sa.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1)) ∨
      (x ∉ flattenNeed e'.ned ∧ (e'.kin = 0 → e'.pro ≠ x) ∧
        ∀ q ∈ e'.req, unproxy sa.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1)) : Quiet sb ep x := by
  refine ⟨fun y b hb => h.blk y b (by rw [← hg]; exact hb), fun b hb => h.epi b (by rw [← hg]; exact hb),
    by rw [hg]; exact h.nprox, fun k e hk => h.ndef k e (by rw [← hg]; exact hk), fun y e' he' => ?_⟩
  rw [hg]
  rcases hc y e' he' with ⟨e0, he0, e1, e2, e3⟩ | h2
  · obtain ⟨a, b, c⟩ := h.call y e0 he0
    refine ⟨by rw [e1]; exact a, fun hk => by rw [(e2 hk).2]; exact b (e2 hk).1, fun q hq => ?_⟩
    rcases e3 q hq with h3 | h3
    · exact c q h3
    · exact h3
  · exact h2

/-- **(QUIET) across ops put in front of blocks, with new proxies**: as `Quiet.prep`, and a new proxy is not the
register and does not stand for it; the old registers read as before. -/
theorem Quiet.prepC {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hso : sb.soft = sa.soft)
    {K : Nat → List Pole}
    (hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, K y ++ b.body, b.fin⟩)
    (hK : ∀ y, ∀ p ∈ K y, x ∉ Opt.poleRegs p)
    (hcond : ∀ k e, HoonMap.get sb.g.cond k = some e → HoonMap.get sa.g.cond k = some e ∨ (k ≠ x ∧ e.1 ≠ x))
    (hun : ∀ r, r < sa.g.re → unproxy sb.g.cond r = unproxy sa.g.cond r) : Quiet sb ep x := by
  have old : ∀ y b', HoonMap.get (unpM sb.g) y = some b' →
      ∃ b, HoonMap.get (unpM sa.g) y = some b ∧ b' = ⟨b.par, K y ++ b.body, b.fin⟩ := by
    intro y b' hb'
    rw [hunp] at hb'
    cases hb : HoonMap.get (unpM sa.g) y with
    | none => rw [hb] at hb'; cases hb'
    | some b => rw [hb] at hb'; exact ⟨b, rfl, (Option.some.inj hb').symm⟩
  refine h.frame hok hso (fun y b' hb' hy hx => ?_) (fun b' hb' hx => ?_) hcond hun
  · obtain ⟨b, hb, rfl⟩ := old y b' hb'
    refine ⟨y, b, hy, hb, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.flatMap_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact absurd hxp (hK y p hp)
      · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  · obtain ⟨b, hb, rfl⟩ := old ep b' hb'
    refine Or.inl ⟨b, hb, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
      rcases mem_dropLast_append hp with hp | hp
      · exact absurd hxp (hK ep p hp)
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hxp⟩)
    · exact List.mem_append_right _ hx

/-- **(QUIET) across a new block that names no register** (the hop block of `+lerf`).  The analogue of
`FamHome.hop`. -/
theorem Quiet.hop {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond) {b0 : Blob}
    (hU : ∀ y, HoonMap.get (unpM sb.g) y = if y = sa.g.bo then some b0 else HoonMap.get (unpM sa.g) y)
    (hb0 : ∀ z, z ∉ b0.body.flatMap Opt.poleRegs ++ Opt.finRegs b0.fin) (hep : ep < sa.g.bo) : Quiet sb ep x := by
  refine h.newBlocks hok hep hso hcond (fun y hy => by rw [hU, if_neg (by omega)]) (fun y b hy hb => ?_)
  rw [hU] at hb
  by_cases e : y = sa.g.bo
  · rw [if_pos e] at hb; cases hb; exact hb0 x
  · rw [if_neg e, hok.unpM_none hy] at hb; cases hb

/-- **(QUIET) across ops put in front of ONE block**, which may be the block `ep`.  The analogue of
`FamHome.prep1`. -/
theorem Quiet.prep1 {sa sb : GenSf TM} {ep x : Nat} (h : Quiet sa ep x) (hok : StOK sa) (hok' : StOK sb)
    (hso : sb.soft = sa.soft) (hcond : sb.g.cond = sa.g.cond) (hbo : sb.g.bo = sa.g.bo) {o : Nat} {K : List Pole}
    {b0 : Blob} (hb : HoonMap.get (unpM sa.g) o = some b0)
    (hat : HoonMap.get (unpM sb.g) o = some ⟨b0.par, K ++ b0.body, b0.fin⟩)
    (hfr : ∀ y, y ≠ o → y < sa.g.bo → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y)
    (hK : ∀ p ∈ K, x ∉ Opt.poleRegs p) : Quiet sb ep x := by
  have hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, (if y = o then K else []) ++ b.body, b.fin⟩ := by
    intro y
    by_cases hy : y = o
    · rw [hy, hat, hb, if_pos rfl]; rfl
    · rw [if_neg hy]
      by_cases hlt : y < sa.g.bo
      · rw [hfr y hy hlt]
        cases HoonMap.get (unpM sa.g) y <;> rfl
      · rw [hok.unpM_none (Nat.le_of_not_lt hlt), hok'.unpM_none (by rw [hbo]; exact Nat.le_of_not_lt hlt)]
        rfl
  exact h.prep hok hso hcond (K := fun y => if y = o then K else []) hunp (fun y p hp hm => by
    by_cases hy : y = o
    · rw [if_pos hy] at hp; exact hK p hp hm
    · rw [if_neg hy] at hp; cases hp)

/-! ## The leaves of (NAMES) that the cases use directly -/

/-- A register that a block names as the open code reads it is the reading of a register that the block names
as written. -/
theorem mem_regs_ren {c : TM (Nat × List Nat)} {b : Blob} {x : Nat}
    (hx : x ∈ (renBlob (unproxy c) b).body.flatMap Opt.poleRegs ++ Opt.finRegs (renBlob (unproxy c) b).fin) :
    ∃ y ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x = unproxy c y := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    rw [poleRegs_renPole] at hxp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxp
    exact ⟨y, List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hy⟩), rfl⟩
  · have hx2 : x ∈ Opt.finRegs (renFin (unproxy c) b.fin) := hx
    rw [finRegs_renFin] at hx2
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx2
    exact ⟨y, List.mem_append_right _ hy, rfl⟩

/-- **(NAMES) across a state with the same open code, calls and proxies.** -/
theorem Names.sameU {sa sb : GenSf TM} (hso : sb.soft = sa.soft)
    (hU : ∀ y, HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y) (hcond : sb.g.cond = sa.g.cond)
    (R E : Nat → Prop) : Names sa sb R E :=
  fun _ _ _ _ _ _ hq => hq.sameU hso hU hcond

/-- **(NAMES) across `+emit` of a block whose registers, as WRITTEN, are new of an earlier state `sa` with the
same open code, calls and proxies, or excused as the open code reads them**: the commonest leaf of a case
(registers by `+re`, then one block).  The analogue of `FamHome.emitRe`. -/
theorem Names.emitRe {sa s : GenSf TM} (hok : StOK sa) (hoks : StOK s) (hso : s.soft = sa.soft)
    (hU : ∀ y, HoonMap.get (unpM s.g) y = HoonMap.get (unpM sa.g) y) (hcond : s.g.cond = sa.g.cond)
    (hbo : sa.g.bo ≤ s.g.bo) (b : Blob) {R E : Nat → Prop}
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, sa.g.re ≤ x ∨ R (unproxy sa.g.cond x)) : Names sa (emitS s b) R E := by
  intro x ep hx hr hep _ hq
  have h1 : Quiet s ep x := hq.sameU hso hU hcond
  refine h1.emit hoks (Nat.lt_of_lt_of_le hep hbo) b (fun hm => ?_)
  obtain ⟨y, hy, rfl⟩ := mem_regs_ren hm
  rw [hcond] at hx hr
  rcases hb y hy with hge | hR
  · rw [unproxy_ge hok hge] at hx
    omega
  · exact hr hR

/-! ## The walk of a gate at blocks (the analogue of `GateFam`, with no premise on the families) -/

/-- **What a gate asks of an entry at a block, without the families**: a block of the state that is a home block
of no open call, its need of registers below `re-gen` that are no proxies, none twice. -/
def EntPre0 (s : GenSf TM) (o : Nat) (sur : Sure LS) : Prop :=
  o < s.g.bo ∧ (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c o) ∧
    (∀ y ∈ flattenNeed sur.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none) ∧ (flattenNeed sur.ned).Nodup

theorem EntPre.pre0 {s : GenSf TM} {o : Nat} {sur : Sure LS} (h : EntPre s o sur) : EntPre0 s o sur :=
  ⟨h.1, h.2.1, fun y hy => ⟨(h.2.2.1 y hy).1, (h.2.2.1 y hy).2.1⟩, h.2.2.2⟩

/-- **What steps at blocks leave for (QUIET)**: a well formed state with the same calls, `re-gen` and `bo-gen`
at least as before, the old proxies the same; a register below `re-gen` that is not of `P` and is quiet at an
old block that is not of `E` is quiet there behind the steps. -/
structure WalkQ (s : GenSf TM) (g' : Gen TM) (P : Nat → Prop) (E : Nat → Prop) : Prop where
  ok : StOK ⟨g', s.soft, s.sofp⟩
  re_le : s.g.re ≤ g'.re
  bo_le : s.g.bo ≤ g'.bo
  cond_old : ∀ k, k < s.g.re → HoonMap.get g'.cond k = HoonMap.get s.g.cond k
  quiet : ∀ ep x, x < s.g.re → ¬ P x → ep < s.g.bo → ¬ E ep → Quiet s ep x → Quiet ⟨g', s.soft, s.sofp⟩ ep x

/-- **The leaf of a gate `f` of a walk at blocks for (QUIET)**, reading the registers `R` besides the entry's
need: the block of the entry is excused. -/
def GateQLeaf (f : Nat → Sure LS → CM TM Unit) (R : Nat → Prop) : Prop :=
  ∀ (o : Nat) (sur : Sure LS) (s : GenSf TM) (g' : Gen TM), f o sur s.g = some ((), g') → StOK s →
    EntPre0 s o sur → (∀ y, R y → y < s.g.re ∧ HoonMap.get s.g.cond y = none) →
    WalkQ s g' (fun x => x ∈ flattenNeed sur.ned ∨ R x) (fun y => y = o)

theorem WalkQ.refl {s : GenSf TM} (hok : StOK s) (P E : Nat → Prop) : WalkQ s s.g P E :=
  ⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ _ _ _ _ h => h⟩

theorem WalkQ.trans {s : GenSf TM} {g1 g2 : Gen TM} {P1 P2 P E1 E2 E : Nat → Prop} (G1 : WalkQ s g1 P1 E1)
    (G2 : WalkQ ⟨g1, s.soft, s.sofp⟩ g2 P2 E2) (hP1 : ∀ x, P1 x → P x) (hP2 : ∀ x, P2 x → P x)
    (hE1 : ∀ y, E1 y → E y) (hE2 : ∀ y, E2 y → E y) : WalkQ s g2 P E :=
  ⟨G2.ok, Nat.le_trans G1.re_le G2.re_le, Nat.le_trans G1.bo_le G2.bo_le,
    fun k hk => by rw [G2.cond_old k (Nat.lt_of_lt_of_le hk G1.re_le), G1.cond_old k hk],
    fun ep x hx hp hep he hq => G2.quiet ep x (Nat.lt_of_lt_of_le hx G1.re_le) (fun h => hp (hP2 x h))
      (Nat.lt_of_lt_of_le hep G1.bo_le) (fun h => he (hE2 ep h))
      (G1.quiet ep x hx (fun h => hp (hP1 x h)) hep (fun h => he (hE1 ep h)) hq)⟩

theorem EntPre0.next {s : GenSf TM} {g' : Gen TM} {P E : Nat → Prop} (G : WalkQ s g' P E) {o : Nat}
    {sur : Sure LS} (h : EntPre0 s o sur) : EntPre0 ⟨g', s.soft, s.sofp⟩ o sur :=
  ⟨Nat.lt_of_lt_of_le h.1 G.bo_le, h.2.1, fun y hy => ⟨Nat.lt_of_lt_of_le (h.2.2.1 y hy).1 G.re_le, by
    show HoonMap.get g'.cond y = none
    rw [G.cond_old y (h.2.2.1 y hy).1]; exact (h.2.2.1 y hy).2⟩, h.2.2.2⟩

/-- **The walk of a gate over entries at blocks that are home blocks of no open call, for (QUIET)**: the
registers of the needs of the entries and `R` are excused, and the blocks of the entries. -/
theorem WalkQ.walk {f : Nat → Sure LS → CM TM Unit} {R : Nat → Prop} (hf : GateQLeaf f R) :
    ∀ (ents : List (LazyEnt LS)) (s : GenSf TM) (g' : Gen TM), StOK s →
      walkEnts f ents s.g = some ((), g') → (∀ y, R y → y < s.g.re ∧ HoonMap.get s.g.cond y = none) →
      (∀ e ∈ ents, EntPre0 s e.o e.sure) →
      WalkQ s g' (fun x => (∃ e ∈ ents, x ∈ flattenNeed e.sure.ned) ∨ R x) (fun y => ∃ e ∈ ents, e.o = y)
  | [], s, g', hok, hw, _, _ => by
    have hw' : some ((), s.g) = some ((), g') := hw
    cases hw'
    exact WalkQ.refl hok _ _
  | e :: rest, s, g', hok, hw, hR, hE => by
    have hw' : (f e.o e.sure s.g).bind (fun p => walkEnts f rest p.2) = some ((), g') := hw
    cases h1 : f e.o e.sure s.g with
    | none => rw [h1] at hw'; cases hw'
    | some p =>
      obtain ⟨u, g1⟩ := p
      rw [h1] at hw'
      have hw2 : walkEnts f rest g1 = some ((), g') := hw'
      have G1 := hf e.o e.sure s g1 h1 hok (hE e (List.mem_cons_self ..)) hR
      have G2 := WalkQ.walk hf rest ⟨g1, s.soft, s.sofp⟩ g' G1.ok hw2
        (fun y hy => ⟨Nat.lt_of_lt_of_le (hR y hy).1 G1.re_le, by
          show HoonMap.get g1.cond y = none
          rw [G1.cond_old y (hR y hy).1]; exact (hR y hy).2⟩)
        (fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next G1)
      exact G1.trans G2
        (fun x hx => hx.elim (fun h => Or.inl ⟨e, List.mem_cons_self .., h⟩) Or.inr)
        (fun x hx => hx.elim (fun ⟨e', he', h⟩ => Or.inl ⟨e', List.mem_cons_of_mem _ he', h⟩) Or.inr)
        (fun y hy => ⟨e, List.mem_cons_self .., hy.symm⟩)
        (fun y ⟨e', he', h⟩ => ⟨e', List.mem_cons_of_mem _ he', h⟩)

/-- **`+walk-lazy` of a gate at blocks, for (QUIET)**: the gate at the block `o` with the sure part, then the
entries. -/
theorem WalkQ.lazy {f : Nat → Sure LS → CM TM Unit} {R : Nat → Prop} (hf : GateQLeaf f R) {o : Nat}
    {laz : Lazy LS} {s : GenSf TM} {g' : Gen TM} (hok : StOK s)
    (hw : walkLazy f o laz s.g = some ((), g')) (hR : ∀ y, R y → y < s.g.re ∧ HoonMap.get s.g.cond y = none)
    (ho : EntPre0 s o laz.sure) (hE : ∀ e ∈ laz.ents, EntPre0 s e.o e.sure) :
    WalkQ s g' (fun x => x ∈ lazyRegs laz ∨ R x) (fun y => y = o ∨ ∃ e ∈ laz.ents, e.o = y) := by
  have W := WalkQ.walk hf (⟨o, default, laz.sure⟩ :: laz.ents) s g' hok hw hR (fun e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ho
    · exact hE e he)
  refine ⟨W.ok, W.re_le, W.bo_le, W.cond_old, fun ep x hx hp hep he hq => W.quiet ep x hx (fun h => hp ?_) hep
    (fun h => he ?_) hq⟩
  · rcases h with ⟨e, he', hm⟩ | h
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact Or.inl (mem_lazyRegs.2 (Or.inl hm))
      · exact Or.inl (mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he', rfl⟩, hm⟩))
    · exact Or.inr h
  · obtain ⟨e, he', rfl⟩ := h
    rcases List.mem_cons.1 he' with rfl | he'
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he', rfl⟩

/-- **(NAMES) across new blocks whose registers, as the open code reads them, are new or excused**, the old
blocks, the calls and the proxies the same.  The analogue of `FamHome.newBlocks`. -/
theorem Names.newBlocks {sa sb : GenSf TM} (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond)
    (hold : ∀ y, y < sa.g.bo → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y) {R : Nat → Prop}
    (hnew : ∀ y b, sa.g.bo ≤ y → HoonMap.get (unpM sb.g) y = some b →
      ∀ z ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, sa.g.re ≤ z ∨ R z) (E : Nat → Prop) :
    Names sa sb R E :=
  fun x _ hx hr hep _ hq => hq.newBlocks hok hep hso hcond hold (fun y b hy hb hm =>
    (hnew y b hy hb x hm).elim (fun h => by omega) hr)

/-- **(NAMES) across new blocks that name no register** (hop blocks).  The analogue of `FamHome.newBare`. -/
theorem Names.newBare {sa sb : GenSf TM} (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond)
    (hold : ∀ y, y < sa.g.bo → HoonMap.get (unpM sb.g) y = HoonMap.get (unpM sa.g) y)
    (hnew : ∀ y b, sa.g.bo ≤ y → HoonMap.get (unpM sb.g) y = some b →
      ∀ z, z ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin) (R E : Nat → Prop) : Names sa sb R E :=
  Names.newBlocks hok hso hcond hold (fun y b hy hb z hz => absurd hz (hnew y b hy hb z)) E

/-- **(NAMES) across ops put in front of blocks** (`K`, as the open code reads them) whose registers are new or
excused, the proxies and the calls the same.  No block is excused.  The analogue of `FamHome.prep`. -/
theorem Names.prep {sa sb : GenSf TM} (hok : StOK sa) (hso : sb.soft = sa.soft)
    (hcond : sb.g.cond = sa.g.cond) {K : Nat → List Pole}
    (hunp : ∀ y, HoonMap.get (unpM sb.g) y =
      (HoonMap.get (unpM sa.g) y).map fun b => ⟨b.par, K y ++ b.body, b.fin⟩) {R : Nat → Prop}
    (hK : ∀ y, ∀ p ∈ K y, ∀ z ∈ Opt.poleRegs p, sa.g.re ≤ z ∨ R z) (E : Nat → Prop) : Names sa sb R E :=
  fun x _ hx hr _ _ hq => hq.prep hok hso hcond hunp (fun y p hp hm =>
    (hK y p hp x hm).elim (fun h => by omega) hr)

/-- (NAMES) reaches a state with the same open code, calls and proxies as its right end. -/
theorem Names.sameR {sa s s' : GenSf TM} {R E : Nat → Prop} (h : Names sa s R E) (hso : s'.soft = s.soft)
    (hU : ∀ y, HoonMap.get (unpM s'.g) y = HoonMap.get (unpM s.g) y) (hcond : s'.g.cond = s.g.cond) :
    Names sa s' R E :=
  fun x ep hx hr hep hE hq => (h x ep hx hr hep hE hq).sameU hso hU hcond

/-- **(NAMES) across one more block at the right end**: its registers, as the open code reads them, are new of
the left end or excused. -/
theorem Names.emitAfter {sa s : GenSf TM} {R E : Nat → Prop} (h : Names sa s R E) (hoks : StOK s)
    (hbo : sa.g.bo ≤ s.g.bo) (b : Blob)
    (hb : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin,
      sa.g.re ≤ unproxy s.g.cond x ∨ R (unproxy s.g.cond x)) : Names sa (emitS s b) R E := by
  intro x ep hx hr hep hE hq
  refine (h x ep hx hr hep hE hq).emit hoks (Nat.lt_of_lt_of_le hep hbo) b (fun hm => ?_)
  obtain ⟨y, hy, rfl⟩ := mem_regs_ren hm
  rcases hb y hy with hge | hR
  · exact absurd hge (Nat.not_le.2 hx)
  · exact hr hR

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in

#print axioms Quiet.prep
open Formalization.SkaModel.RunSpec in
#print axioms Quiet.ofCalls
open Formalization.SkaModel.RunSpec in
#print axioms Names.emitRe
