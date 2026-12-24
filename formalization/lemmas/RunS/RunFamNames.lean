import lemmas.RunS.RunFamGate
import lemmas.RunS.RunFamUse
import lemmas.RunS.RunNamesLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The frame of the NAMES of a call: the vocabulary (track RN1, thirty-eighth run, Fable 5.2)

What the birth of the soft call of a deferred `%mean` asks (finding F2 of the run): the registers of `sub-ned`
are named by the pop op of the epilogue block since BEFORE the run of the hinted formula, and must be named by
nothing else behind it.  This file fixes the statement that a post carries (the field `names` of `Post`,
`PostN`, `Tail` since the thirty-ninth run, with no premise) and proves its two ends.

* `Quiet s ep x` (`RunFamDef.lean`): the register occurs nowhere in the state but in the last op of the block
  `ep`.
* `Unused.quiet`, `Unused.emitPop`: the producer's end (a register that occurs nowhere, then `+emit` of a block
  whose last op names it).
* `Quiet.home`: the consumer's end (`Home` of the register for any call of kind `%mean` with that epilogue: what
  `FamHome.born` asks).
* `Names sa sb R E` (`RunFamDef.lean`, with `Names.refl`, `.trans`, `.wide`): **the frame**: a register below `re-gen` of `sa` that is not of `R` (the registers of the
  goal) stays quiet at an old block `ep` that is not of `E` (the blocks of the entries of the goal's need: the
  cut of `+meet-lax` moves the code of such a block to a new one).  `Names.refl`, `Names.trans`.

The statement of `Names` for the posts was a hypothesis of the design in the thirty-eighth run (the row `sUseFrH`
of H74 read at one block, with the clause of the ops in front of the pop op); since the thirty-ninth run it is a
field of every post, proved at every site.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A register that occurs nowhere is quiet at any block. -/
theorem Unused.quiet {s : GenSf TM} {x : Nat} (h : Unused s x) (ep : Nat) : Quiet s ep x :=
  ⟨fun y b hb _ => h.blk y b hb,
    fun b hb hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
        exact h.blk ep b hb (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, List.dropLast_subset _ hp, hxp⟩))
      · exact h.blk ep b hb (List.mem_append_right _ hx),
    h.nprox, h.ndef, h.call⟩

/-- **The consumer's end**: a register that is quiet at `ep` and that nothing of the state writes (`hd`: for the
field `par` of `Home`, since the forty-first run: no block has it as a parameter) is at home of any call of kind
`%mean` whose epilogue is `ep`. -/
theorem Quiet.home {s : GenSf TM} {ep x : Nat} (h : Quiet s ep x) (hd : NoDef s x) (o : Nat) {c : SoftCall}
    {body : Noun} (hk : c.kin = 2) (ha : c.aux = some (ep, body)) : Home s o c x :=
  ⟨fun y b hb hy => h.blk y b hb (fun e => hy (Or.inr (Or.inr (Or.inl ⟨hk, body, by rw [e]; exact ha⟩)))),
    fun ep' body' b _ ha' hb => by
      rw [ha] at ha'
      cases ha'
      exact h.epi b hb,
    fun y e' he' q hq => ((h.call y e' he').2.2 q hq).1, fun y e' he' _ => (h.call y e' he').1,
    fun y e' he' hk' => (h.call y e' he').2.1 hk', h.nprox, h.ndef,
    fun y e' he' _ q hq => ((h.call y e' he').2.2 q hq).2,
    fun y b hb hx => hd.blk y b hb (List.mem_append_left _ hx)⟩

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

/-! ## (QUIET) across a step with (USES)

The other generic leaves are in `RunNamesLeaf.lean`. -/

/-- **(QUIET) across a step at a block other than `ep`**: a register below `re-gen` that is not of the (USES) of
the step. -/
theorem Quiet.use {s : GenSf TM} {g' : Gen TM} {o : Nat} {P : Nat → Prop} {Tg : List Nat → Prop}
    (hok : StOK s) (st : StepU s.g g' (· = o) Tg) (hu : UseG s.g g' o P) {ep x : Nat} (hx : x < s.g.re)
    (hP : ¬ P x) (hne : o ≠ ep) (hep : ep < s.g.bo) (h : Quiet s ep x) : Quiet ⟨g', s.soft, s.sofp⟩ ep x := by
  have key : ∀ y b', (y = o ∨ s.g.bo ≤ y) → HoonMap.get (unpM g') y = some b' → x ∉ bregs b' := by
    intro y b' hy hb' hm
    rcases hu.new y b' hy hb' x hm with h1 | h1 | ⟨b, hb, hxb⟩
    · omega
    · exact hP h1
    · exact h.blk o b hb hne hxb
  refine ⟨fun y b' hb' hy hm => ?_, fun b' hb' hm => ?_, ?_, fun k e hk he => ?_, fun y e' he' =>
    ⟨(h.call y e' he').1, (h.call y e' he').2.1, fun q hq => ⟨?_, ((h.call y e' he').2.2 q hq).2⟩⟩⟩
  · have hb'' : HoonMap.get (unpM g') y = some b' := hb'
    by_cases hyo : y = o ∨ s.g.bo ≤ y
    · exact key y b' hyo hb'' hm
    · have hy' := not_or.1 hyo
      rw [st.frameU hok.gok y (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact h.blk y b' hb'' hy hm
  · have hb'' : HoonMap.get (unpM g') ep = some b' := hb'
    rw [st.frameU hok.gok ep hep (fun e => hne e.symm)] at hb''
    exact h.epi b' hb'' hm
  · show HoonMap.get g'.cond x = none
    rw [st.cond_old x hx]; exact h.nprox
  · have hk' : HoonMap.get g'.cond k = some e := hk
    rcases hu.cond k e hk' with h1 | ⟨_, h2 | h2⟩
    · exact h.ndef k e h1 he
    · omega
    · exact hP (he ▸ h2)
  · have he'' : HoonMap.get s.soft y = some e' := he'
    show unproxy g'.cond q.1 ≠ x
    rw [unproxy_congr (st.cond_old q.1 (hok.soft.req y e' he'' q hq).1)]
    exact ((h.call y e' he'').2.2 q hq).1

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms Quiet.home
open Formalization.SkaModel.RunSpec in
#print axioms Unused.emitPop
open Formalization.SkaModel.RunSpec in
#print axioms Names.trans
open Formalization.SkaModel.RunSpec in
#print axioms Quiet.use
