import lemmas.RunS.RunFamGate

/-! # The frame of the NAMES of a call: the vocabulary (track RN1, thirty-eighth run, Fable 5.2)

What the birth of the soft call of a deferred `%mean` asks (finding F2 of the run, `DeferNames` in
`RunFamDef.lean`): the registers of `sub-ned` are named by the pop op of the epilogue block since BEFORE the run
of the hinted formula, and must be named by nothing else behind it.  No post carries that yet.  This file fixes
the statement that a post would carry and proves its two ends; NO LAW CITES IT YET.

* `Quiet s ep x`: the register occurs nowhere in the state but in the last op of the block `ep`.
* `Unused.quiet`, `Unused.emitPop`: the producer's end (a register that occurs nowhere, then `+emit` of a block
  whose last op names it).
* `Quiet.home`: the consumer's end (`Home` of the register for any call of kind `%mean` with that epilogue: what
  `FamHome.born` asks).
* `Names sa sb R E`: **the frame**: a register below `re-gen` of `sa` that is not of `R` (the registers of the
  goal) stays quiet at an old block `ep` that is not of `E` (the blocks of the entries of the goal's need: the
  cut of `+meet-lax` moves the code of such a block to a new one).  `Names.refl`, `Names.trans`.

The statement of `Names` for the posts is a HYPOTHESIS of the design: it is the row `sUseFrH` of H74 (0 false)
read at one block, with the clause of the ops in front of the pop op, which no row holds.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(QUIET)**: the register `x` occurs nowhere in the state but in the last op of the block `ep`.  No other
block of the open code names it, nor do the terminator of `ep` and its ops in front of the last; it is no proxy
and what no proxy stands for; no open call has it in its need, as its product, as the source or in the need of
a recorded request. -/
structure Quiet (s : GenSf TM) (ep : Nat) (x : Nat) : Prop where
  blk : ∀ y b, HoonMap.get (unpM s.g) y = some b → y ≠ ep →
    x ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  epi : ∀ b, HoonMap.get (unpM s.g) ep = some b →
    x ∉ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  nprox : HoonMap.get s.g.cond x = none
  ndef : ∀ k e, HoonMap.get s.g.cond k = some e → e.1 ≠ x
  call : ∀ y e', HoonMap.get s.soft y = some e' → x ∉ flattenNeed e'.ned ∧ (e'.kin = 0 → e'.pro ≠ x) ∧
    ∀ q ∈ e'.req, unproxy s.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1

/-- A register that occurs nowhere is quiet at any block. -/
theorem Unused.quiet {s : GenSf TM} {x : Nat} (h : Unused s x) (ep : Nat) : Quiet s ep x :=
  ⟨fun y b hb _ => h.blk y b hb,
    fun b hb hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact h.blk ep b hb (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩))
      · exact h.blk ep b hb (List.mem_append_right _ hx),
    h.nprox, h.ndef, h.call⟩

/-- **The consumer's end**: a register that is quiet at `ep` is at home of any call of kind `%mean` whose
epilogue is `ep`. -/
theorem Quiet.home {s : GenSf TM} {ep x : Nat} (h : Quiet s ep x) (o : Nat) {c : SoftCall} {body : Noun}
    (hk : c.kin = 2) (ha : c.aux = some (ep, body)) : Home s o c x :=
  ⟨fun y b hb hy => h.blk y b hb (fun e => hy (Or.inr (Or.inr ⟨hk, body, by rw [e]; exact ha⟩))),
    fun ep' body' b _ ha' hb => by
      rw [ha] at ha'
      cases ha'
      exact h.epi b hb,
    fun y e' he' q hq => ((h.call y e' he').2.2 q hq).1, fun y e' he' _ => (h.call y e' he').1,
    fun y e' he' hk' => (h.call y e' he').2.1 hk', h.nprox, h.ndef,
    fun y e' he' _ q hq => ((h.call y e' he').2.2 q hq).2⟩

/-- **The producer's end**: a register that occurs nowhere, then `+emit` of a block that names it in its last
op alone (as the open code reads the block): the register is quiet at the new block. -/
theorem Unused.emitPop {s : GenSf TM} {x : Nat} (hu : Unused s x) (b : Blob)
    (hb : ∀ y ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, unproxy s.g.cond y ≠ x) :
    Quiet (emitS s b) s.g.bo x := by
  have hc : (emitS s b).g.cond = s.g.cond := rfl
  refine ⟨fun y b' hb' hy => ?_, fun b' hb' hm => ?_, by rw [hc]; exact hu.nprox,
    fun k e hk => hu.ndef k e (by rw [← hc]; exact hk), fun y e' he' => hu.call y e' he'⟩
  · rw [get_unpM_emitS, if_neg hy] at hb'
    exact hu.blk y b' hb'
  · rw [get_unpM_emitS, if_pos rfl] at hb'
    cases hb'
    have hx' : ∃ y ∈ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x = unproxy s.g.cond y := by
      rcases List.mem_append.1 hm with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        have hp' : p ∈ (b.body.dropLast).map (renPole (unproxy s.g.cond)) := by
          rw [List.map_dropLast]; exact hp
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp'
        rw [poleRegs_renPole] at hxp
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxp
        exact ⟨y, List.mem_append_left _ (List.mem_flatMap.2 ⟨p0, hp0, hy⟩), rfl⟩
      · have hx2 : x ∈ Opt.finRegs (renFin (unproxy s.g.cond) b.fin) := hx
        rw [finRegs_renFin] at hx2
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx2
        exact ⟨y, List.mem_append_right _ hy, rfl⟩
    obtain ⟨y, hy, e⟩ := hx'
    exact hb y hy e.symm

/-- **(NAMES)** from `sa` to `sb`, with the excused registers `R` and the excused blocks `E`: an old register
that is not of `R`, quiet at an old block that is not of `E`, is quiet there behind the step. -/
def Names (sa sb : GenSf TM) (R : Nat → Prop) (E : Nat → Prop) : Prop :=
  ∀ x ep, x < sa.g.re → ¬ R x → ep < sa.g.bo → ¬ E ep → Quiet sa ep x → Quiet sb ep x

theorem Names.refl (s : GenSf TM) (R E : Nat → Prop) : Names s s R E := fun _ _ _ _ _ _ h => h

/-- Two steps in a row: the registers and the blocks that the second excuses are new for the first or excused
by it. -/
theorem Names.trans {sa s1 sb : GenSf TM} {R R' E E' : Nat → Prop} (h1 : Names sa s1 R E)
    (h2 : Names s1 sb R' E') (hre : sa.g.re ≤ s1.g.re) (hbo : sa.g.bo ≤ s1.g.bo)
    (hR : ∀ x, x < sa.g.re → R' x → R x) (hE : ∀ ep, ep < sa.g.bo → E' ep → E ep) : Names sa sb R E :=
  fun x ep hx hr hep he hq =>
    h2 x ep (Nat.lt_of_lt_of_le hx hre) (fun h => hr (hR x hx h)) (Nat.lt_of_lt_of_le hep hbo)
      (fun h => he (hE ep hep h)) (h1 x ep hx hr hep he hq)

theorem Names.wide {sa sb : GenSf TM} {R R' E E' : Nat → Prop} (h : Names sa sb R E)
    (hR : ∀ x, x < sa.g.re → R x → R' x) (hE : ∀ ep, ep < sa.g.bo → E ep → E' ep) : Names sa sb R' E' :=
  fun x ep hx hr hep he hq => h x ep hx (fun h' => hr (hR x hx h')) hep (fun h' => he (hE ep hep h')) hq

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms Quiet.home
open Formalization.SkaModel.RunSpec in
#print axioms Unused.emitPop
open Formalization.SkaModel.RunSpec in
#print axioms Names.trans
